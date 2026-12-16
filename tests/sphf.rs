//! Tests for the SPHFs of §2.

use ark_bls12_381::{Bls12_381, Fr, G1Projective, G2Projective};
use ark_ec::{AffineRepr, PrimeGroup};
use ark_std::{
    UniformRand, Zero,
    rand::{SeedableRng, rngs::StdRng},
};
use qanizk::{
    Error,
    params::{DhStatement, Params},
    sphf::{Conjunction, DhSphf, OrSphf, OrWitness, Sphf},
    switchers::{self, DisjunctionSphf, Switcher, SwitcherParams, TransformedWitness},
};

type E = Bls12_381;

fn rng(seed: u64) -> StdRng {
    StdRng::seed_from_u64(seed)
}

#[test]
fn dh_sphf_correct_in_both_groups() {
    let mut rng = rng(1);
    let w = Fr::rand(&mut rng);
    let r = Fr::rand(&mut rng);

    let g = G1Projective::generator();
    let s = DhSphf { basis: [g, g * w] };
    let hk = s.hash_kg(&mut rng);
    let hp = s.proj_kg(&hk);
    let word = [g * r, g * w * r];
    assert_eq!(s.hash(&hk, &word), s.proj_hash(&hp, &word, &r));

    let g = G2Projective::generator();
    let s = DhSphf { basis: [g * w, g] };
    let hk = s.hash_kg(&mut rng);
    let hp = s.proj_kg(&hk);
    let word = [g * w * r, g * r];
    assert_eq!(s.hash(&hk, &word), s.proj_hash(&hp, &word, &r));
}

/// Perfect smoothness made concrete: keys `hk` and `hk + t·(w, −1)` share the
/// projection key, and their hashes differ by `t·(w x₀ − x₁)`, which is
/// non-zero exactly when the word is outside the language.
#[test]
fn dh_sphf_smoothness_witnessed_by_kernel_keys() {
    let mut rng = rng(2);
    let w = Fr::rand(&mut rng);
    let g = G1Projective::generator();
    let s = DhSphf { basis: [g, g * w] };
    let hk = s.hash_kg(&mut rng);
    let t = Fr::rand(&mut rng);
    let hk2 = [hk[0] + t * w, hk[1] - t];
    assert_eq!(s.proj_kg(&hk), s.proj_kg(&hk2));

    let outside = [G1Projective::rand(&mut rng), G1Projective::rand(&mut rng)];
    assert_ne!(s.hash(&hk, &outside), s.hash(&hk2, &outside));
    let r = Fr::rand(&mut rng);
    let inside = [g * r, g * w * r];
    assert_eq!(s.hash(&hk, &inside), s.hash(&hk2, &inside));
}

fn or_sphf(w: Fr, y: Fr) -> OrSphf<E> {
    let g1 = G1Projective::generator();
    let g2 = G2Projective::generator();
    OrSphf {
        l1: [g1, g1 * w],
        l2: [g2 * y, g2],
    }
}

#[test]
fn or_sphf_correct_with_either_witness() {
    let mut rng = rng(3);
    let (w, y) = (Fr::rand(&mut rng), Fr::rand(&mut rng));
    let s = or_sphf(w, y);
    let hk = s.hash_kg(&mut rng);
    let hp = s.proj_kg(&hk);
    let (r, t) = (Fr::rand(&mut rng), Fr::rand(&mut rng));
    let c_in = [s.l1[0] * r, s.l1[1] * r];
    let e_in = [s.l2[0] * t, s.l2[1] * t];
    let c_out = [G1Projective::rand(&mut rng), G1Projective::rand(&mut rng)];
    let e_out = [G2Projective::rand(&mut rng), G2Projective::rand(&mut rng)];

    let word = (c_in, e_out);
    assert_eq!(
        s.hash(&hk, &word),
        s.proj_hash(&hp, &word, &OrWitness::Left(r))
    );
    let word = (c_out, e_in);
    assert_eq!(
        s.hash(&hk, &word),
        s.proj_hash(&hp, &word, &OrWitness::Right(t))
    );
    let word = (c_in, e_in);
    assert_eq!(
        s.hash(&hk, &word),
        s.proj_hash(&hp, &word, &OrWitness::Left(r))
    );
    assert_eq!(
        s.hash(&hk, &word),
        s.proj_hash(&hp, &word, &OrWitness::Right(t))
    );
}

/// Smoothness of the two-language disjunction: the key `α + t·u vᵀ` with
/// `u = (w, −1)`, `v = (1, −y)` has the same projection key, and the hashes
/// differ by `t·(w c₀ − c₁)(e₀ − y e₁)`, i.e. exactly when both disjuncts fail.
#[test]
fn or_sphf_smoothness_witnessed_by_kernel_keys() {
    let mut rng = rng(4);
    let (w, y) = (Fr::rand(&mut rng), Fr::rand(&mut rng));
    let s = or_sphf(w, y);
    let hk = s.hash_kg(&mut rng);
    let t = Fr::rand(&mut rng);
    let (u, v) = ([w, -Fr::from(1u64)], [Fr::from(1u64), -y]);
    let hk2: [[Fr; 2]; 2] =
        core::array::from_fn(|i| core::array::from_fn(|j| hk[i][j] + t * u[i] * v[j]));
    assert_eq!(s.proj_kg(&hk), s.proj_kg(&hk2));

    let r = Fr::rand(&mut rng);
    let c_in = [s.l1[0] * r, s.l1[1] * r];
    let e_in = [s.l2[0] * r, s.l2[1] * r];
    let c_out = [G1Projective::rand(&mut rng), G1Projective::rand(&mut rng)];
    let e_out = [G2Projective::rand(&mut rng), G2Projective::rand(&mut rng)];

    assert_ne!(s.hash(&hk, &(c_out, e_out)), s.hash(&hk2, &(c_out, e_out)));
    for word in [(c_in, e_out), (c_out, e_in), (c_in, e_in)] {
        assert_eq!(s.hash(&hk, &word), s.hash(&hk2, &word));
    }
}

#[test]
fn conjunction_is_correct() {
    let mut rng = rng(5);
    let g = G1Projective::generator();
    let comps: Vec<_> = (0..3)
        .map(|_| DhSphf {
            basis: [g, g * Fr::rand(&mut rng)],
        })
        .collect();
    let s = Conjunction {
        components: comps.clone(),
    };
    let rs: Vec<Fr> = (0..3).map(|_| Fr::rand(&mut rng)).collect();
    let word: Vec<_> = comps
        .iter()
        .zip(&rs)
        .map(|(c, r)| [c.basis[0] * r, c.basis[1] * r])
        .collect();
    let hk = s.hash_kg(&mut rng);
    let hp = s.proj_kg(&hk);
    assert_eq!(s.hash(&hk, &word), s.proj_hash(&hp, &word, &rs));
    assert!(!s.hash(&hk, &word).is_zero());
}

fn disjunction_setup(seed: u64) -> (StdRng, Params<E>, SwitcherParams<E>) {
    let mut rng = rng(seed);
    let params = Params::<E>::setup(&mut rng);
    let sp = SwitcherParams::setup(&params, &mut rng);
    (rng, params, sp)
}

fn statements(
    rng: &mut StdRng,
    params: &Params<E>,
    n: usize,
    k: usize,
) -> (Vec<DhStatement<E>>, Fr) {
    let r = Fr::rand(rng);
    let st = (0..n)
        .map(|i| {
            if i == k {
                DhStatement::from_witness(params, &r)
            } else {
                DhStatement::random(rng)
            }
        })
        .collect();
    (st, r)
}

#[test]
fn disjunction_sphf_correct_for_every_branch() {
    let (mut rng, params, sp) = disjunction_setup(6);
    for n in 1..=5 {
        let sphf = DisjunctionSphf::new(sp, n);
        let hk = sphf.hash_kg(&mut rng);
        let hp = sphf.proj_kg(&hk);
        for k in 0..n {
            let (st, r) = statements(&mut rng, &params, n, k);
            let (word, wit) = switchers::trans(&sp, &st, k, &r, &mut rng).unwrap();
            assert_eq!(
                sphf.hash(&hk, &word),
                sphf.proj_hash(&hp, &word, &wit),
                "n={n} k={k}"
            );
        }
    }
}

/// Lemma 2.6: the product of the switchers is `(A₁⋯Aₙ Y^r, G^r)`, a DH pair
/// after dividing by `G` exactly when `A₁⋯Aₙ = G`.
#[test]
fn elgamal_switchers_lemma_2_6() {
    let (mut rng, params, sp) = disjunction_setup(7);
    let (st, r) = statements(&mut rng, &params, 4, 2);
    let (word, wit) = switchers::trans(&sp, &st, 2, &r, &mut rng).unwrap();
    let prod = switchers::product(&word.switchers);
    let g = params.g2.into_group();
    assert_eq!(prod.e0 - g, sp.y.into_group() * wit.product);
    assert_eq!(prod.e1, g * wit.product);

    // Exactly one switcher is false: E_k is not (Y^s, G^s).
    for (i, (e, w)) in word.switchers.iter().zip(&wit.clauses).enumerate() {
        match w {
            OrWitness::Right(s) => {
                assert_ne!(i, 2);
                assert_eq!(*e, Switcher::encrypt(&sp, false, s));
            }
            OrWitness::Left(_) => assert_eq!(i, 2),
        }
    }
}

/// A cheater with no true statement can make every clause true by using only
/// true switchers, but then `Prod` is false and the projected hash it can
/// compute does not match.
#[test]
fn all_true_switchers_violate_the_product_constraint() {
    let (mut rng, _, sp) = disjunction_setup(8);
    let n = 3;
    let sphf = DisjunctionSphf::new(sp, n);
    let hk = sphf.hash_kg(&mut rng);
    let hp = sphf.proj_kg(&hk);
    let st: Vec<_> = (0..n).map(|_| DhStatement::random(&mut rng)).collect();
    let coins: Vec<Fr> = (0..n).map(|_| Fr::rand(&mut rng)).collect();
    let word = switchers::TransformedInstance {
        statements: st,
        switchers: coins
            .iter()
            .map(|c| Switcher::encrypt(&sp, false, c))
            .collect(),
    };
    let wit = TransformedWitness {
        clauses: coins.iter().map(|c| OrWitness::Right(*c)).collect(),
        product: coins.iter().copied().sum(),
    };
    assert_ne!(sphf.hash(&hk, &word), sphf.proj_hash(&hp, &word, &wit));
}

#[test]
fn trans_errors() {
    let (mut rng, params, sp) = disjunction_setup(9);
    let (st, r) = statements(&mut rng, &params, 3, 0);
    assert_eq!(
        switchers::trans(&sp, &[], 0, &r, &mut rng).unwrap_err(),
        Error::EmptyDisjunction
    );
    assert_eq!(
        switchers::trans(&sp, &st, 5, &r, &mut rng).unwrap_err(),
        Error::IndexOutOfRange { index: 5, len: 3 }
    );
    assert_eq!(
        switchers::trans(&sp, &st, 1, &r, &mut rng).unwrap_err(),
        Error::InvalidWitness
    );
}

//! Tests for the n-way QA-NIZK (§3.5).

use ark_bls12_381::{Bls12_381, Fr, G1Affine};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use ark_std::{
    UniformRand,
    rand::{SeedableRng, rngs::StdRng},
};
use qanizk::{
    Error,
    crs::{Crs, Share, Trapdoor, random_share},
    efficiency,
    orn::{self, Proof},
    params::{DhStatement, Params},
};

type E = Bls12_381;

fn setup(seed: u64) -> (StdRng, Params<E>, Crs<E>, Trapdoor<E>) {
    let mut rng = StdRng::seed_from_u64(seed);
    let params = Params::<E>::setup(&mut rng);
    let (crs, td) = Crs::generate(&params, &mut rng);
    (rng, params, crs, td)
}

fn instance(rng: &mut StdRng, params: &Params<E>, n: usize, k: usize) -> (Vec<DhStatement<E>>, Fr) {
    let r = Fr::rand(rng);
    let stmts = (0..n)
        .map(|i| {
            if i == k {
                DhStatement::from_witness(params, &r)
            } else {
                DhStatement::random(rng)
            }
        })
        .collect();
    (stmts, r)
}

#[test]
fn completeness_for_every_branch() {
    let (mut rng, params, crs, _) = setup(1);
    for n in 1..=5 {
        for k in 0..n {
            let (stmts, r) = instance(&mut rng, &params, n, k);
            let p = orn::prove(&crs, &stmts, k, &r, &mut rng).unwrap();
            assert_eq!(p.arity(), n);
            assert!(orn::verify(&crs, &stmts, &p), "n={n} k={k}");
            assert!(
                orn::verify_batched(&crs, &stmts, &p, &mut rng),
                "n={n} k={k}"
            );
        }
    }
}

#[test]
fn simulation_verifies_for_false_statements() {
    let (mut rng, _, crs, td) = setup(2);
    for n in 1..=5 {
        let stmts: Vec<_> = (0..n).map(|_| DhStatement::random(&mut rng)).collect();
        let p = orn::simulate(&crs, &td, &stmts, &mut rng).unwrap();
        assert!(orn::verify(&crs, &stmts, &p));
        assert!(orn::verify_batched(&crs, &stmts, &p, &mut rng));
    }
}

/// Theorem 3.8, zero-knowledge: the real proof for branch `k` with coins
/// `(κᵢ)_{i≠k}` is the simulated proof with the same split of `γ`.
#[test]
fn zero_knowledge_real_equals_simulated() {
    let (mut rng, params, crs, td) = setup(3);
    for n in 1..=4 {
        for k in 0..n {
            let (stmts, r) = instance(&mut rng, &params, n, k);
            let seed = (10 * n + k) as u64;
            let real = orn::prove(&crs, &stmts, k, &r, &mut StdRng::seed_from_u64(seed)).unwrap();

            let mut coins = StdRng::seed_from_u64(seed);
            let mut shares: Vec<Share<E>> = (0..n)
                .map(|i| {
                    if i == k {
                        [Fr::from(0u64); 4]
                    } else {
                        random_share::<E, _>(&mut coins)
                    }
                })
                .collect();
            let mut kappa_k = td.0;
            for (i, s) in shares.iter().enumerate() {
                if i != k {
                    for j in 0..4 {
                        kappa_k[j] -= s[j];
                    }
                }
            }
            shares[k] = kappa_k;
            let sim = orn::simulate_with_shares(&crs, &td, &stmts, &shares[..n - 1]).unwrap();
            assert_eq!(real, sim, "n={n} k={k}");
        }
    }
}

#[test]
fn errors() {
    let (mut rng, params, crs, td) = setup(4);
    let (stmts, r) = instance(&mut rng, &params, 3, 1);
    assert_eq!(
        orn::prove(&crs, &[], 0, &r, &mut rng),
        Err(Error::EmptyDisjunction)
    );
    assert_eq!(
        orn::prove(&crs, &stmts, 3, &r, &mut rng),
        Err(Error::IndexOutOfRange { index: 3, len: 3 })
    );
    assert_eq!(
        orn::prove(&crs, &stmts, 0, &r, &mut rng),
        Err(Error::InvalidWitness)
    );
    assert_eq!(
        orn::simulate(&crs, &td, &[], &mut rng),
        Err(Error::EmptyDisjunction)
    );
}

#[test]
fn malformed_and_tampered_proofs_are_rejected() {
    let (mut rng, params, crs, _) = setup(5);
    let (stmts, r) = instance(&mut rng, &params, 4, 2);
    let p = orn::prove(&crs, &stmts, 2, &r, &mut rng).unwrap();

    // Wrong number of statements or blocks.
    assert!(!orn::verify(&crs, &stmts[..3], &p));
    let mut q = p.clone();
    q.blocks.pop();
    assert!(!orn::verify(&crs, &stmts, &q));
    assert!(!orn::verify_batched(&crs, &stmts, &q, &mut rng));

    // Tampered sub-proof.
    let mut q = p.clone();
    q.pis[0][1] = G1Affine::rand(&mut rng);
    assert!(!orn::verify(&crs, &stmts, &q));
    assert!(!orn::verify_batched(&crs, &stmts, &q, &mut rng));

    // Inconsistent block halves (consistency equation).
    let mut q = p.clone();
    q.blocks[1].g1[0] = G1Affine::rand(&mut rng);
    assert!(!orn::verify(&crs, &stmts, &q));
    assert!(!orn::verify_batched(&crs, &stmts, &q, &mut rng));

    // Swapping two blocks changes the derived block and breaks the proof.
    let mut q = p.clone();
    q.blocks.swap(0, 1);
    assert!(!orn::verify(&crs, &stmts, &q));
}

#[test]
fn size_matches_table_1() {
    let (mut rng, params, crs, _) = setup(6);
    let (g1b, g2b) = efficiency::BLS12_381_POINT_BYTES;
    for n in 1..=6 {
        let (stmts, r) = instance(&mut rng, &params, n, n - 1);
        let p = orn::prove(&crs, &stmts, n - 1, &r, &mut rng).unwrap();
        let mut bytes = Vec::new();
        p.serialize_compressed(&mut bytes).unwrap();
        // Two u64 length prefixes for the two vectors.
        assert_eq!(bytes.len(), efficiency::ours(n).bytes(g1b, g2b) + 16);
        let q = Proof::<E>::deserialize_compressed(&bytes[..]).unwrap();
        assert!(orn::verify(&crs, &stmts, &q));
    }
}

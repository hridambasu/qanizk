//! Tests for the two-branch QA-NIZK (§3.2).

use ark_bls12_381::{Bls12_381, Fr, G1Affine, G1Projective, G2Affine};
use ark_ec::{AffineRepr, CurveGroup};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use ark_std::{
    UniformRand,
    rand::{SeedableRng, rngs::StdRng},
};
use qanizk::{
    Error,
    crs::{Block, Crs, Trapdoor, random_share},
    efficiency,
    or2::{self, Equation, Proof, Statement, Witness},
    params::{DhStatement, Params},
};

type E = Bls12_381;

fn setup(seed: u64) -> (StdRng, Params<E>, Crs<E>, Trapdoor<E>) {
    let mut rng = StdRng::seed_from_u64(seed);
    let params = Params::<E>::setup(&mut rng);
    let (crs, td) = Crs::generate(&params, &mut rng);
    (rng, params, crs, td)
}

#[test]
fn completeness_left_and_right() {
    let (mut rng, params, crs, _) = setup(1);
    for _ in 0..4 {
        let r = Fr::rand(&mut rng);
        let true_c = DhStatement::from_witness(&params, &r);
        let false_c = DhStatement::random(&mut rng);

        let left = Statement {
            c1: true_c,
            c2: false_c,
        };
        let p = or2::prove(&crs, &left, &Witness::Left(r), &mut rng).unwrap();
        assert!(or2::verify(&crs, &left, &p));
        assert!(or2::verify_batched(&crs, &left, &p, &mut rng));

        let right = Statement {
            c1: false_c,
            c2: true_c,
        };
        let p = or2::prove(&crs, &right, &Witness::Right(r), &mut rng).unwrap();
        assert!(or2::verify(&crs, &right, &p));
        assert!(or2::verify_batched(&crs, &right, &p, &mut rng));
    }
}

#[test]
fn completeness_when_both_are_true() {
    let (mut rng, params, crs, _) = setup(2);
    let (r1, r2) = (Fr::rand(&mut rng), Fr::rand(&mut rng));
    let stmt = Statement {
        c1: DhStatement::from_witness(&params, &r1),
        c2: DhStatement::from_witness(&params, &r2),
    };
    for w in [Witness::Left(r1), Witness::Right(r2)] {
        let p = or2::prove(&crs, &stmt, &w, &mut rng).unwrap();
        assert!(or2::verify(&crs, &stmt, &p));
    }
}

#[test]
fn prover_rejects_wrong_witness() {
    let (mut rng, params, crs, _) = setup(3);
    let r = Fr::rand(&mut rng);
    let stmt = Statement {
        c1: DhStatement::from_witness(&params, &r),
        c2: DhStatement::random(&mut rng),
    };
    assert_eq!(
        or2::prove(&crs, &stmt, &Witness::Right(r), &mut rng),
        Err(Error::InvalidWitness)
    );
    assert_eq!(
        or2::prove(&crs, &stmt, &Witness::Left(r + Fr::from(1u64)), &mut rng),
        Err(Error::InvalidWitness)
    );
}

#[test]
fn simulation_verifies_for_false_statements() {
    let (mut rng, _, crs, td) = setup(4);
    let stmt = Statement {
        c1: DhStatement::random(&mut rng),
        c2: DhStatement::random(&mut rng),
    };
    let p = or2::simulate(&crs, &td, &stmt, &mut rng);
    assert!(or2::verify(&crs, &stmt, &p));
    assert!(or2::verify_batched(&crs, &stmt, &p, &mut rng));
}

/// Theorem 3.3: the real proof with coins α (left) or β (right) equals the
/// simulated proof with coins α or γ − β.
#[test]
fn zero_knowledge_real_equals_simulated() {
    let (mut rng, params, crs, td) = setup(5);
    let r = Fr::rand(&mut rng);
    let t = DhStatement::from_witness(&params, &r);
    let f = DhStatement::random(&mut rng);

    let left = Statement { c1: t, c2: f };
    let mut coins = StdRng::seed_from_u64(99);
    let real = or2::prove(&crs, &left, &Witness::Left(r), &mut coins).unwrap();
    let alpha = random_share::<E, _>(&mut StdRng::seed_from_u64(99));
    assert_eq!(real, or2::simulate_with_share(&crs, &td, &left, &alpha));

    let right = Statement { c1: f, c2: t };
    let real = or2::prove(
        &crs,
        &right,
        &Witness::Right(r),
        &mut StdRng::seed_from_u64(7),
    )
    .unwrap();
    let beta = random_share::<E, _>(&mut StdRng::seed_from_u64(7));
    let alpha: [Fr; 4] = core::array::from_fn(|i| td.0[i] - beta[i]);
    assert_eq!(real, or2::simulate_with_share(&crs, &td, &right, &alpha));
}

#[test]
fn tampered_proofs_are_rejected() {
    let (mut rng, params, crs, _) = setup(6);
    let r = Fr::rand(&mut rng);
    let stmt = Statement {
        c1: DhStatement::from_witness(&params, &r),
        c2: DhStatement::random(&mut rng),
    };
    let p = or2::prove(&crs, &stmt, &Witness::Left(r), &mut rng).unwrap();
    for i in 0..4 {
        let mut q = p;
        q.pi[i] = (q.pi[i].into_group() + G1Projective::rand(&mut rng)).into_affine();
        assert!(!or2::verify(&crs, &stmt, &q));
        assert!(!or2::verify_batched(&crs, &stmt, &q, &mut rng));
    }
    let mut q = p;
    q.crs1.g1[0] = G1Affine::rand(&mut rng);
    assert!(!or2::verify(&crs, &stmt, &q));
    assert!(!or2::verify_batched(&crs, &stmt, &q, &mut rng));

    // The same proof does not verify for another statement.
    let other = Statement {
        c1: DhStatement::random(&mut rng),
        c2: stmt.c2,
    };
    assert!(!or2::verify(&crs, &other, &p));
}

/// The attack on the previous version (App. E, item 1), adapted to the
/// corrected scheme: for the false statement `C₁ = (g₁, 1)`, `C₂ = (1, h₁)`
/// the proof `Π = 1`, `CRS₁[3,4] = (CRS₀[3], 1)` satisfies (5) and (6); only
/// the consistency equation (7) rejects it.
#[test]
fn equation_seven_blocks_the_trapdoor_free_forgery() {
    let (mut rng, params, crs, _) = setup(7);
    let o1 = G1Affine::zero();
    let stmt = Statement {
        c1: DhStatement {
            u1: params.g1,
            u2: o1,
        },
        c2: DhStatement {
            u1: o1,
            u2: params.h1,
        },
    };
    // Both disjuncts are false (h₁ ≠ 1).
    for r in [Fr::from(0u64), Fr::from(1u64)] {
        assert!(!stmt.c1.is_opened_by(&params, &r) && !stmt.c2.is_opened_by(&params, &r));
    }

    let candidates_g1 = [
        [o1, o1],
        crs.crs0.g1,
        [params.g1, params.h1],
        [G1Affine::rand(&mut rng), G1Affine::rand(&mut rng)],
    ];
    for g1_half in candidates_g1 {
        let mut forged = Proof::<E> {
            pi: [o1; 4],
            crs1: crs.crs0,
        };
        forged.crs1.g1 = g1_half;
        forged.crs1.g2 = [crs.crs0.g2[0], G2Affine::zero()];

        assert!(or2::verify_equation(&crs, &stmt, &forged, Equation::Five));
        assert!(or2::verify_equation(&crs, &stmt, &forged, Equation::Six));
        assert!(!or2::verify_equation(&crs, &stmt, &forged, Equation::Seven));
        assert!(!or2::verify(&crs, &stmt, &forged));
        assert!(!or2::verify_batched(&crs, &stmt, &forged, &mut rng));
    }
}

/// Lemma 3.1, first direction: a valid proof satisfies (8) for all weights,
/// including degenerate ones.
#[test]
fn batched_equation_accepts_valid_proofs_for_all_weights() {
    let (mut rng, params, crs, _) = setup(8);
    let r = Fr::rand(&mut rng);
    let stmt = Statement {
        c1: DhStatement::random(&mut rng),
        c2: DhStatement::from_witness(&params, &r),
    };
    let p = or2::prove(&crs, &stmt, &Witness::Right(r), &mut rng).unwrap();
    let zero = Fr::from(0u64);
    for (w1, w2) in [(zero, zero), (Fr::from(1u64), zero), (zero, Fr::from(5u64))] {
        assert!(or2::verify_batched_with(&crs, &stmt, &p, &w1, &w2));
    }
}

/// A proof whose `CRS₁` halves come from two different matrices fails (7),
/// and therefore (8) for random weights.
#[test]
fn inconsistent_on_the_fly_block_is_rejected() {
    let (mut rng, params, crs, _) = setup(9);
    let r = Fr::rand(&mut rng);
    let stmt = Statement {
        c1: DhStatement::from_witness(&params, &r),
        c2: DhStatement::random(&mut rng),
    };
    let mut p = or2::prove(&crs, &stmt, &Witness::Left(r), &mut rng).unwrap();
    let other = Block::from_share(&params, &random_share::<E, _>(&mut rng)).to_affine();
    p.crs1.g1 = other.g1;
    assert!(!or2::verify_equation(&crs, &stmt, &p, Equation::Seven));
    assert!(!or2::verify_batched(&crs, &stmt, &p, &mut rng));
}

#[test]
fn serialization_round_trip_and_size() {
    let (mut rng, params, crs, _) = setup(10);
    let r = Fr::rand(&mut rng);
    let stmt = Statement {
        c1: DhStatement::from_witness(&params, &r),
        c2: DhStatement::random(&mut rng),
    };
    let p = or2::prove(&crs, &stmt, &Witness::Left(r), &mut rng).unwrap();

    let mut bytes = Vec::new();
    p.serialize_compressed(&mut bytes).unwrap();
    let (g1b, g2b) = efficiency::BLS12_381_POINT_BYTES;
    assert_eq!(bytes.len(), efficiency::ours(2).bytes(g1b, g2b));
    assert_eq!(bytes.len(), 480);

    let q = Proof::<E>::deserialize_compressed(&bytes[..]).unwrap();
    assert_eq!(p, q);
    assert!(or2::verify(&crs, &stmt, &q));

    let mut crs_bytes = Vec::new();
    crs.serialize_compressed(&mut crs_bytes).unwrap();
    assert_eq!(
        Crs::<E>::deserialize_compressed(&crs_bytes[..]).unwrap(),
        crs
    );
}

//! Prove and verify `C₁ ∈ L_ρ ∨ C₂ ∈ L_ρ` without revealing which disjunct is
//! true, then the same for an n-way disjunction.
//!
//! Run with `cargo run --release --example or_proof`.

use std::time::Instant;

use ark_bls12_381::{Bls12_381, Fr};
use ark_serialize::CanonicalSerialize;
use ark_std::{
    UniformRand,
    rand::{SeedableRng, rngs::StdRng},
};
use qanizk::{
    crs::Crs,
    efficiency, or2, orn,
    params::{DhStatement, Params},
};

fn main() {
    let rng = &mut StdRng::from_entropy();

    let params = Params::<Bls12_381>::setup(rng);
    let (crs, _trapdoor) = Crs::generate(&params, rng);

    // Two disjuncts: the prover knows r for C₂ only.
    let r = Fr::rand(rng);
    let stmt = or2::Statement {
        c1: DhStatement::random(rng),
        c2: DhStatement::from_witness(&params, &r),
    };

    let t = Instant::now();
    let proof = or2::prove(&crs, &stmt, &or2::Witness::Right(r), rng).expect("valid witness");
    let t_prove = t.elapsed();

    let t = Instant::now();
    let ok = or2::verify(&crs, &stmt, &proof);
    let t_verify = t.elapsed();

    let t = Instant::now();
    let ok_batched = or2::verify_batched(&crs, &stmt, &proof, rng);
    let t_batched = t.elapsed();

    println!("Two-way disjunction of DH statements (BLS12-381)");
    println!("  proof size        : {} bytes", proof.compressed_size());
    println!("  prove             : {t_prove:?}");
    println!("  verify (5)-(7)    : {t_verify:?} -> {ok}");
    println!("  verify batched (8): {t_batched:?} -> {ok_batched}");
    assert!(ok && ok_batched);

    println!();
    println!("n-way disjunctions");
    println!(
        "  {:>3}  {:>8}  {:>12}  {:>12}",
        "n", "bytes", "verify", "batched"
    );
    for n in [2usize, 4, 8, 16] {
        let k = n / 2;
        let r = Fr::rand(rng);
        let stmts: Vec<_> = (0..n)
            .map(|i| {
                if i == k {
                    DhStatement::from_witness(&params, &r)
                } else {
                    DhStatement::random(rng)
                }
            })
            .collect();
        let proof = orn::prove(&crs, &stmts, k, &r, rng).expect("valid witness");

        let t = Instant::now();
        assert!(orn::verify(&crs, &stmts, &proof));
        let tv = t.elapsed();
        let t = Instant::now();
        assert!(orn::verify_batched(&crs, &stmts, &proof, rng));
        let tb = t.elapsed();

        let (g1, g2) = efficiency::BLS12_381_POINT_BYTES;
        println!(
            "  {n:>3}  {:>8}  {tv:>12.2?}  {tb:>12.2?}",
            efficiency::ours(n).bytes(g1, g2)
        );
    }
}

//! SPHF with pre-processing for `C₁ ∈ L ∨ … ∨ Cₙ ∈ L` using ElGamal switchers.
//!
//! The hashing party (holding `hk`) and the projecting party (holding a
//! witness for one statement) derive the same value in `G_T`. With no true
//! statement, the hash is uniform given `hp`.
//!
//! Run with `cargo run --release --example sphf_disjunction`.

use ark_bls12_381::{Bls12_381, Fr};
use ark_std::{
    UniformRand,
    rand::{SeedableRng, rngs::StdRng},
};
use qanizk::{
    params::{DhStatement, Params},
    sphf::Sphf,
    switchers::{self, DisjunctionSphf, SwitcherParams},
};

fn main() {
    let rng = &mut StdRng::from_entropy();
    let params = Params::<Bls12_381>::setup(rng);
    let sp = SwitcherParams::setup(&params, rng);

    let n = 5;
    let k = 3;
    let r = Fr::rand(rng);
    let statements: Vec<_> = (0..n)
        .map(|i| {
            if i == k {
                DhStatement::from_witness(&params, &r)
            } else {
                DhStatement::random(rng)
            }
        })
        .collect();

    // Verifier side: keys.
    let sphf = DisjunctionSphf::new(sp, n);
    let hk = sphf.hash_kg(rng);
    let hp = sphf.proj_kg(&hk);

    // Prover side: Trans adds the switchers (false at k, true elsewhere).
    let (word, witness) = switchers::trans(&sp, &statements, k, &r, rng).expect("valid witness");

    let h = sphf.hash(&hk, &word);
    let ph = sphf.proj_hash(&hp, &word, &witness);
    println!("{n}-way disjunction, witness for statement {k}");
    println!("  Hash == ProjHash: {}", h == ph);
    assert_eq!(h, ph);
}

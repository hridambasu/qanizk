//! # qanizk
//!
//! Quasi-adaptive non-interactive zero-knowledge (QA-NIZK) arguments and smooth
//! projective hash functions (SPHFs) for **disjunctions of linear languages**,
//! following *"Efficient QA-NIZK for General Disjunction of Linear Languages"*
//! (corrected version).
//!
//! The crate is generic over any [`ark_ec::pairing::Pairing`]; tests, examples
//! and benchmarks use BLS12-381.
//!
//! ## What is implemented
//!
//! | Paper            | Module                         | Content                                                   |
//! |------------------|--------------------------------|-----------------------------------------------------------|
//! | §3.1, App. B.7   | [`params`], [`crs`]            | `Gen_par`, `Gen_crs`, the Kiltz–Wee block `CRS(v)`         |
//! | §3.2, eq. (1)–(7)| [`or2`]                        | QA-NIZK for `C₁ ∈ L_ρ ∨ C₂ ∈ L_ρ` (DH language)            |
//! | §3.2, eq. (8)    | [`or2::verify_batched`]        | single batched pairing-product equation (6 pairings)       |
//! | §3.5             | [`orn`]                        | QA-NIZK for `C₁ ∈ L_ρ ∨ … ∨ Cₙ ∈ L_ρ`                       |
//! | §2.2–2.3, App. C | [`sphf`]                       | SPHF trait, DH KV-SPHF, conjunction of SPHFs               |
//! | §2.1             | [`sphf::OrSphf`]               | two-language disjunction SPHF over a pairing               |
//! | §2.2, Ex. 2.5    | [`switchers`]                  | ElGamal switchers, `Trans`, n-way disjunction SPHF         |
//! | §3.4, Table 1    | [`efficiency`]                 | proof-size and pairing-count formulas                      |
//!
//! ## Notation
//!
//! The paper writes groups multiplicatively (`g₁^r`, `CRS₀/CRS₁`); the code
//! uses the additive notation of `arkworks` (`g1 * r`, `crs0 - crs1`).
//! Pairing-product equations are checked as a single multi-pairing that must
//! equal the identity of `G_T`.
//!
//! ## Quick start
//!
//! ```
//! use ark_bls12_381::{Bls12_381, Fr};
//! use ark_std::{UniformRand, test_rng};
//! use qanizk::{crs::Crs, or2, params::{DhStatement, Params}};
//!
//! let rng = &mut test_rng();
//! let params = Params::<Bls12_381>::setup(rng);
//! let (crs, _trapdoor) = Crs::generate(&params, rng);
//!
//! // C₁ is a DH tuple with witness r; C₂ is an arbitrary (false) statement.
//! let r = Fr::rand(rng);
//! let c1 = DhStatement::from_witness(&params, &r);
//! let c2 = DhStatement::random(rng);
//! let stmt = or2::Statement { c1, c2 };
//!
//! let proof = or2::prove(&crs, &stmt, &or2::Witness::Left(r), rng).unwrap();
//! assert!(or2::verify(&crs, &stmt, &proof));
//! assert!(or2::verify_batched(&crs, &stmt, &proof, rng));
//! ```
//!
//! ## Security
//!
//! The argument is perfectly complete and perfectly zero-knowledge; soundness
//! holds in the algebraic group model under the (2,2)-discrete-logarithm
//! assumption (Theorems 3.2, 3.3, 3.6 and 3.8 of the paper). This is research
//! code: it has not been audited and is not constant-time.

#![forbid(unsafe_code)]
#![deny(missing_docs)]

pub mod crs;
pub mod efficiency;
pub mod error;
pub mod or2;
pub mod orn;
pub mod params;
pub mod sphf;
pub mod switchers;

mod util;

pub use error::Error;

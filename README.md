# qanizk

[![CI](https://github.com/hridambasu/qanizk/actions/workflows/ci.yml/badge.svg)](https://github.com/hridambasu/qanizk/actions/workflows/ci.yml)
[![License: MIT OR Apache-2.0](https://img.shields.io/badge/license-MIT%20OR%20Apache--2.0-blue.svg)](#license)

A Rust implementation of **quasi-adaptive NIZK arguments and smooth projective hash functions for disjunctions of linear languages**, following the paper *Efficient QA-NIZK for General Disjunction of Linear Languages* (corrected version).

The prover shows that **at least one** of `n` Diffie–Hellman statements holds, without revealing which one. For two statements the proof is **6 elements of G₁ and 2 of G₂ (480 bytes on BLS12-381)**, verified with 3 pairing-product equations, or a single batched equation with 6 pairings. The equivalent Groth–Sahai proof has 14 + 18 elements and 8 equations.

The crate is generic over any `arkworks` pairing; tests, examples and benchmarks use BLS12-381.

## Contents

| Paper | Module | What |
|---|---|---|
| §3.1, App. B.7 | `params`, `crs` | `Gen_par`, `Gen_crs`, the Kiltz–Wee block `CRS(v)` |
| §3.2, eqs. (1)–(7) | `or2` | QA-NIZK for `C₁ ∈ L ∨ C₂ ∈ L` (prove, verify, simulate) |
| §3.2, eq. (8) | `or2::verify_batched` | one batched pairing-product equation, 6 pairings |
| §3.5 | `orn` | QA-NIZK for `C₁ ∈ L ∨ … ∨ Cₙ ∈ L`, plus batched verification |
| §2.2–2.3, App. C | `sphf` | SPHF trait, DH KV-SPHF, conjunction of SPHFs |
| §2.1 | `sphf::OrSphf` | two-language disjunction SPHF over a pairing |
| §2.2, Ex. 2.5, Lem. 2.6 | `switchers` | ElGamal switchers, `Trans`, SPHF for n-way disjunctions |
| §3.4, Table 1 | `efficiency` | proof-size and equation-count formulas |

## The construction in brief

The language is `L = {(g₁ʳ, h₁ʳ)}` in G₁. For `v ∈ Z_p⁴` the CRS block is

```
CRS(v) = ( g₁^v₁ h₁^v₃ ,  g₁^v₂ h₁^v₄ ,  g₂^v₁ h₂^v₂ ,  g₂^v₃ h₂^v₄ )  ∈ G₁² × G₂²
```

and the fixed CRS is `CRS₀ = CRS(γ)` with trapdoor `γ`. To prove `C₁ ∨ C₂`, the prover splits the trapdoor **on the fly**, `γ = α + β`. It picks the share of the branch it cannot prove at random and simulates that branch with it. The other share is then fixed by `CRS₀`, and proving that branch needs the witness. The proof is `Π ∈ G₁⁴` plus the block `CRS₁ = CRS(α)`. The verifier derives `CRS₂ = CRS₀ / CRS₁` itself and checks

```
(5)  e(Π₁₁, g₂) e(Π₁₂, h₂)          = e(u₁₁, CRS₂[3]) e(u₁₂, CRS₂[4])
(6)  e(Π₂₁, g₂) e(Π₂₂, h₂)          = e(u₂₁, CRS₁[3]) e(u₂₂, CRS₁[4])
(7)  e(CRS₁[1], g₂) e(CRS₁[2], h₂)  = e(g₁, CRS₁[3]) e(h₁, CRS₁[4])
```

Equation (7) ties the two halves of `CRS₁` to a single matrix. That forces any accepted split of the trapdoor to be scalar, which is what makes the argument sound. Without (7) a proof for a false statement can be built with no trapdoor at all. `cargo run --example forgery` shows this:

```
False statement C1 = (g1, 1), C2 = (1, h1); proof built without any trapdoor.
  (5) Kiltz-Wee check of C1: passes
  (6) Kiltz-Wee check of C2: passes
  (7) consistency of CRS1  : FAILS
Verifier decision: reject
```

For `n` statements the trapdoor is split as `γ = κ₁ + … + κₙ`. The proof carries one sub-proof per statement and `n − 1` blocks, and the verifier derives the last block.

## Usage

```toml
[dependencies]
qanizk = { git = "https://github.com/hridambasu/qanizk" }
ark-bls12-381 = "0.6"
ark-std = { version = "0.6", features = ["getrandom"] }
```

```rust
use ark_bls12_381::{Bls12_381, Fr};
use ark_std::{UniformRand, rand::{SeedableRng, rngs::StdRng}};
use qanizk::{crs::Crs, or2, orn, params::{DhStatement, Params}};

let rng = &mut StdRng::from_entropy();
let params = Params::<Bls12_381>::setup(rng);
let (crs, _trapdoor) = Crs::generate(&params, rng);

// Two statements; the prover knows r for the second one only.
let r = Fr::rand(rng);
let stmt = or2::Statement {
    c1: DhStatement::random(rng),
    c2: DhStatement::from_witness(&params, &r),
};
let proof = or2::prove(&crs, &stmt, &or2::Witness::Right(r), rng)?;
assert!(or2::verify(&crs, &stmt, &proof));
assert!(or2::verify_batched(&crs, &stmt, &proof, rng));

// n statements; the witness is for index k.
let k = 2;
let stmts: Vec<_> = (0..5)
    .map(|i| if i == k { DhStatement::from_witness(&params, &r) } else { DhStatement::random(rng) })
    .collect();
let proof = orn::prove(&crs, &stmts, k, &r, rng)?;
assert!(orn::verify(&crs, &stmts, &proof));
```

Proofs, statements and the CRS implement `CanonicalSerialize` / `CanonicalDeserialize`. Deserialization checks that points are on the curve and in the prime-order subgroup.

### SPHF for n-way disjunctions

```rust
use qanizk::{sphf::Sphf, switchers::{self, DisjunctionSphf, SwitcherParams}};

let sp = SwitcherParams::setup(&params, rng);
let sphf = DisjunctionSphf::new(sp, stmts.len());
let hk = sphf.hash_kg(rng);           // verifier
let hp = sphf.proj_kg(&hk);
let (word, w) = switchers::trans(&sp, &stmts, k, &r, rng)?;   // prover adds the switchers
assert_eq!(sphf.hash(&hk, &word), sphf.proj_hash(&hp, &word, &w));
```

`Trans` adds one ElGamal switcher per statement: false at the prover's branch, true everywhere else. A product constraint ensures at least one switcher is false. Each clause `Cᵢ ∈ L ∨ Eᵢ true` uses a pairing-based disjunction SPHF, and the clause hashes are combined in G_T.

## Sizes and cost

Table 1 of the paper, checked against the serialized proofs in `tests/orn.rs`:

| | G₁ | G₂ | pairing-product equations |
|---|---|---|---|
| Groth–Sahai | 6n + 2 | 4n + 10 | 3n + 2 |
| **This work** | **4n − 2** | **2n − 2** | **2n − 1** (one batched eq.: 2n + 2 pairings) |

`cargo run --release --example or_proof` on a 2-core cloud VM:

| n | proof (bytes) | verify | batched verify |
|---|---|---|---|
| 2 | 480 | 5.7 ms | 4.3 ms |
| 4 | 1 248 | 13.2 ms | 7.6 ms |
| 8 | 2 784 | 28.1 ms | 13.7 ms |
| 16 | 5 856 | 58.8 ms | 27.2 ms |

`cargo bench` runs Criterion benchmarks for proving, simulation, verification and the SPHF.

## Tests

```
cargo test --release
```

The tests cover each property the paper proves:

* **Completeness** (Thm. 3.2, 3.8): every branch, `n = 1…5`, and when both statements are true.
* **Zero-knowledge** (Thm. 3.3, 3.8): the real proof with given coins is *byte-for-byte equal* to the simulated proof with the matching split of `γ`.
* **Soundness checks**: the trapdoor-free forgery passes (5) and (6) and is rejected by (7). Tampered, truncated and reordered proofs are rejected, as are proofs with inconsistent block halves.
* **Batch verification** (Lem. 3.1): valid proofs pass for all weights, including degenerate ones, and invalid ones fail.
* **SPHF correctness** (Thm. 2.2) for the DH, disjunction, conjunction and switcher SPHFs.
* **Smoothness** (Thm. 2.4), made concrete. With known exponents, the test builds two hashing keys that share a projection key. Their hashes agree on every word of the language and differ on every word outside it.
* **Switchers** (Lem. 2.6): the switcher product is a DH pair exactly when one switcher is false. A cheater using only true switchers fails the product constraint.
* **Sizes**: serialized proofs match Table 1.

## Security notes

* The argument is perfectly complete and perfectly zero-knowledge. The paper proves soundness in the **algebraic group model** under the **(2,2)-discrete-logarithm** assumption, with advantage at most `Adv^(2,2)-dl + 4/p`. A standard-model proof under SXDH is an open problem.
* The parameters `h₁ = g₁^w`, `h₂ = g₂^a` and the CRS must come from a trusted setup. Anyone who knows `γ` can simulate proofs for false statements.
* Batched verification draws its weights from the RNG passed in, so use a cryptographically secure RNG.
* This is research code. It has **not been audited** and is not constant-time. Do not use it in production.

## Out of scope

* **Mixed-group disjunctions** (§2.4, Prop. 2.7) are a statement about switcher exponents. They are not implemented as a separate API.
* **Range proofs** (§4). The paper shows that range statements need branch-dependent language parameters, and that the natural extension of this construction to that case is unsound. No range-proof API is provided.
* **Groth–Sahai** is included only through the proof-size formulas in `efficiency`.

## Layout

```
src/
  params.rs     Gen_par, DH statements
  crs.rs        CRS(v), CRS₀, trapdoor
  or2.rs        two-way QA-NIZK (§3.2)
  orn.rs        n-way QA-NIZK (§3.5)
  sphf.rs       SPHF trait, DH / disjunction / conjunction SPHFs
  switchers.rs  ElGamal switchers, Trans, n-way disjunction SPHF
  efficiency.rs Table 1
examples/       or_proof, forgery, sphf_disjunction
benches/        Criterion benchmarks
tests/          integration tests
```

## License

Licensed under either of [Apache License 2.0](LICENSE-APACHE) or [MIT license](LICENSE-MIT), at your option.

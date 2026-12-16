//! QA-NIZK for the disjunction of two Diffie–Hellman statements (§3.2).
//!
//! Statement: `C = (C₁, C₂) = ((u₁₁, u₁₂), (u₂₁, u₂₂))` with `C₁ ∈ L_ρ` or `C₂ ∈ L_ρ`.
//!
//! The prover splits the trapdoor `γ = α + β` on the fly. The share of the
//! branch it cannot prove is chosen freely (so that branch is simulated); the
//! other share is then fixed by `CRS₀`, and the prover needs the witness for it.
//! The proof is `P = (Π, CRS₁)` with `Π ∈ G₁⁴` and `CRS₁ = CRS(α) ∈ G₁² × G₂²`:
//! **six elements of `G₁` and two of `G₂`**.
//!
//! The verifier derives `CRS₂[3,4] = CRS₀[3,4] / CRS₁[3,4]` and checks
//!
//! ```text
//! (5)  e(Π₁₁, g₂) e(Π₁₂, h₂) = e(u₁₁, CRS₂[3]) e(u₁₂, CRS₂[4])
//! (6)  e(Π₂₁, g₂) e(Π₂₂, h₂) = e(u₂₁, CRS₁[3]) e(u₂₂, CRS₁[4])
//! (7)  e(CRS₁[1], g₂) e(CRS₁[2], h₂) = e(g₁, CRS₁[3]) e(h₁, CRS₁[4])
//! ```
//!
//! Equation (7) certifies that the `G₁` and `G₂` halves of `CRS₁` come from one
//! matrix; without it the scheme is forgeable (see [`verify_equation`] and the
//! `forgery` example).

use ark_ec::{AffineRepr, CurveGroup, pairing::Pairing};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use ark_std::{UniformRand, rand::Rng};

use crate::{
    Error,
    crs::{Block, BlockAffine, Crs, Share, Trapdoor, random_share},
    params::DhStatement,
    util::pairing_product_is_zero,
};

/// The statement `C₁ ∈ L_ρ ∨ C₂ ∈ L_ρ`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, CanonicalSerialize, CanonicalDeserialize)]
pub struct Statement<E: Pairing> {
    /// First disjunct `C₁ = (u₁₁, u₁₂)`.
    pub c1: DhStatement<E>,
    /// Second disjunct `C₂ = (u₂₁, u₂₂)`.
    pub c2: DhStatement<E>,
}

/// A witness for one of the two disjuncts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Witness<F> {
    /// `r₁` with `C₁ = (g₁^{r₁}, h₁^{r₁})`.
    Left(F),
    /// `r₂` with `C₂ = (g₁^{r₂}, h₁^{r₂})`.
    Right(F),
}

/// A proof `P = (Π, CRS₁)`: `(6, 2)` group elements.
#[derive(Clone, Copy, Debug, PartialEq, Eq, CanonicalSerialize, CanonicalDeserialize)]
pub struct Proof<E: Pairing> {
    /// `Π = (Π₁₁, Π₁₂, Π₂₁, Π₂₂) ∈ G₁⁴`.
    pub pi: [E::G1Affine; 4],
    /// The on-the-fly block `CRS₁ = CRS(α)`.
    pub crs1: BlockAffine<E>,
}

/// Labels for the three verification equations of §3.2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Equation {
    /// Equation (5): Kiltz–Wee check of `C₁` against `CRS₂`.
    Five,
    /// Equation (6): Kiltz–Wee check of `C₂` against `CRS₁`.
    Six,
    /// Equation (7): consistency of the two halves of `CRS₁`.
    Seven,
}

/// `(x^{v₁} y^{v₃}, x^{v₂} y^{v₄})`, the two columns of eq. (1)–(4) computed
/// from a share (simulation).
fn simulate_column<E: Pairing>(c: &DhStatement<E>, v: &Share<E>) -> [E::G1; 2] {
    let (x, y) = (c.u1.into_group(), c.u2.into_group());
    [x * v[0] + y * v[2], x * v[1] + y * v[3]]
}

/// `(CRS[1]^r, CRS[2]^r)`, the two columns computed from a witness.
fn witness_column<E: Pairing>(block: &Block<E>, r: &E::ScalarField) -> [E::G1; 2] {
    [block.g1[0] * r, block.g1[1] * r]
}

fn assemble<E: Pairing>(col1: [E::G1; 2], col2: [E::G1; 2], crs1: &Block<E>) -> Proof<E> {
    let pi = E::G1::normalize_batch(&[col1[0], col1[1], col2[0], col2[1]]);
    Proof {
        pi: [pi[0], pi[1], pi[2], pi[3]],
        crs1: crs1.to_affine(),
    }
}

/// `Prove(crs, C, w)`.
///
/// With `Witness::Left(r₁)` the prover samples `α`, sets `CRS₁ = CRS(α)` and
/// `CRS₂[1,2] = CRS₀[1,2] / CRS₁[1,2]`, proves `C₁` with `CRS₂` and simulates
/// `C₂` with `α`. With `Witness::Right(r₂)` it samples `β` and proceeds
/// symmetrically. Returns [`Error::InvalidWitness`] if the witness does not open
/// the corresponding disjunct.
pub fn prove<E: Pairing, R: Rng + ?Sized>(
    crs: &Crs<E>,
    stmt: &Statement<E>,
    witness: &Witness<E::ScalarField>,
    rng: &mut R,
) -> Result<Proof<E>, Error> {
    let params = &crs.params;
    let crs0 = crs.crs0.to_group();
    match witness {
        Witness::Left(r1) => {
            if !stmt.c1.is_opened_by(params, r1) {
                return Err(Error::InvalidWitness);
            }
            let alpha = random_share::<E, _>(rng);
            let crs1 = Block::from_share(params, &alpha);
            let crs2 = crs0 - crs1; // only the G₁ half is used
            Ok(assemble(
                witness_column(&crs2, r1),
                simulate_column(&stmt.c2, &alpha),
                &crs1,
            ))
        }
        Witness::Right(r2) => {
            if !stmt.c2.is_opened_by(params, r2) {
                return Err(Error::InvalidWitness);
            }
            let beta = random_share::<E, _>(rng);
            let crs2 = Block::from_share(params, &beta);
            let crs1 = crs0 - crs2;
            Ok(assemble(
                simulate_column(&stmt.c1, &beta),
                witness_column(&crs1, r2),
                &crs1,
            ))
        }
    }
}

/// `Sim(crs, γ, C)`: samples `α`, sets `β = γ − α` and simulates both columns.
/// Works for every statement, true or false.
pub fn simulate<E: Pairing, R: Rng + ?Sized>(
    crs: &Crs<E>,
    trapdoor: &Trapdoor<E>,
    stmt: &Statement<E>,
    rng: &mut R,
) -> Proof<E> {
    let alpha = random_share::<E, _>(rng);
    simulate_with_share(crs, trapdoor, stmt, &alpha)
}

/// Simulation with explicit coins `α` (used to show that the real and the
/// simulated proofs coincide for matching coins, Theorem 3.3).
pub fn simulate_with_share<E: Pairing>(
    crs: &Crs<E>,
    trapdoor: &Trapdoor<E>,
    stmt: &Statement<E>,
    alpha: &Share<E>,
) -> Proof<E> {
    let gamma = &trapdoor.0;
    let beta: Share<E> = core::array::from_fn(|i| gamma[i] - alpha[i]);
    let crs1 = Block::from_share(&crs.params, alpha);
    assemble(
        simulate_column(&stmt.c1, &beta),
        simulate_column(&stmt.c2, alpha),
        &crs1,
    )
}

/// Checks a single verification equation. Exposed so that the role of each
/// equation can be demonstrated; use [`verify`] or [`verify_batched`] to verify.
pub fn verify_equation<E: Pairing>(
    crs: &Crs<E>,
    stmt: &Statement<E>,
    proof: &Proof<E>,
    eq: Equation,
) -> bool {
    let p = &crs.params;
    let (g1, h1) = (p.g1.into_group(), p.h1.into_group());
    let (g2, h2) = (p.g2.into_group(), p.h2.into_group());
    let pi: [E::G1; 4] = proof.pi.map(|x| x.into_group());
    let crs0 = crs.crs0.to_group();
    let crs1 = proof.crs1.to_group();
    let u = |c: &DhStatement<E>| (c.u1.into_group(), c.u2.into_group());
    match eq {
        Equation::Five => {
            let (u11, u12) = u(&stmt.c1);
            let crs2 = [crs0.g2[0] - crs1.g2[0], crs0.g2[1] - crs1.g2[1]];
            pairing_product_is_zero::<E>([pi[0], pi[1], -u11, -u12], [g2, h2, crs2[0], crs2[1]])
        }
        Equation::Six => {
            let (u21, u22) = u(&stmt.c2);
            pairing_product_is_zero::<E>(
                [pi[2], pi[3], -u21, -u22],
                [g2, h2, crs1.g2[0], crs1.g2[1]],
            )
        }
        Equation::Seven => pairing_product_is_zero::<E>(
            [crs1.g1[0], crs1.g1[1], -g1, -h1],
            [g2, h2, crs1.g2[0], crs1.g2[1]],
        ),
    }
}

/// `Verify(crs, C, P)`: checks equations (5), (6) and (7) (12 pairings, three
/// final exponentiations).
pub fn verify<E: Pairing>(crs: &Crs<E>, stmt: &Statement<E>, proof: &Proof<E>) -> bool {
    [Equation::Five, Equation::Six, Equation::Seven]
        .into_iter()
        .all(|eq| verify_equation(crs, stmt, proof, eq))
}

/// Batched verification, equation (8): with fresh random `w₁, w₂`,
///
/// ```text
/// e(Π₁₁ Π₂₁^{w₁} CRS₁[1]^{w₂}, g₂) e(Π₁₂ Π₂₂^{w₁} CRS₁[2]^{w₂}, h₂)
///   = e(u₁₁, CRS₀[3]) e(u₁₂, CRS₀[4])
///     e(u₂₁^{w₁} u₁₁^{-1} g₁^{w₂}, CRS₁[3]) e(u₂₂^{w₁} u₁₂^{-1} h₁^{w₂}, CRS₁[4]).
/// ```
///
/// Six pairings and one final exponentiation. A proof that fails one of
/// (5)–(7) passes with probability at most `1/p` over `(w₁, w₂)` (Lemma 3.1).
pub fn verify_batched<E: Pairing, R: Rng + ?Sized>(
    crs: &Crs<E>,
    stmt: &Statement<E>,
    proof: &Proof<E>,
    rng: &mut R,
) -> bool {
    let w1 = E::ScalarField::rand(rng);
    let w2 = E::ScalarField::rand(rng);
    verify_batched_with(crs, stmt, proof, &w1, &w2)
}

/// Equation (8) for given weights `w₁, w₂`.
pub fn verify_batched_with<E: Pairing>(
    crs: &Crs<E>,
    stmt: &Statement<E>,
    proof: &Proof<E>,
    w1: &E::ScalarField,
    w2: &E::ScalarField,
) -> bool {
    let p = &crs.params;
    let (g1, h1) = (p.g1.into_group(), p.h1.into_group());
    let (g2, h2) = (p.g2.into_group(), p.h2.into_group());
    let pi: [E::G1; 4] = proof.pi.map(|x| x.into_group());
    let crs0 = crs.crs0.to_group();
    let crs1 = proof.crs1.to_group();
    let (u11, u12) = (stmt.c1.u1.into_group(), stmt.c1.u2.into_group());
    let (u21, u22) = (stmt.c2.u1.into_group(), stmt.c2.u2.into_group());

    let lhs1 = pi[0] + pi[2] * w1 + crs1.g1[0] * w2;
    let lhs2 = pi[1] + pi[3] * w1 + crs1.g1[1] * w2;
    let rhs3 = u21 * w1 - u11 + g1 * w2;
    let rhs4 = u22 * w1 - u12 + h1 * w2;
    pairing_product_is_zero::<E>(
        [lhs1, lhs2, -u11, -u12, -rhs3, -rhs4],
        [g2, h2, crs0.g2[0], crs0.g2[1], crs1.g2[0], crs1.g2[1]],
    )
}

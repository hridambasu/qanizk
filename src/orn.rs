//! QA-NIZK for a disjunction of `n` Diffie–Hellman statements (§3.5).
//!
//! Statement: `C₁ ∈ L_ρ ∨ … ∨ Cₙ ∈ L_ρ`, `n ≥ 1`. The prover splits the
//! trapdoor as `γ = κ₁ + … + κₙ`. With a witness for `C_k` it samples the
//! `n − 1` shares `κᵢ`, `i ≠ k`, and `κ_k` is fixed by `CRS₀`. The proof is
//!
//! * a sub-proof `Πᵢ = (Πᵢ₁, Πᵢ₂) ∈ G₁²` for every `i ∈ [n]`, computed with the
//!   witness for `i = k` and simulated with `κᵢ` otherwise;
//! * the blocks `CRSᵢ = CRS(κᵢ)` for `i ∈ [n − 1]`; the verifier derives
//!   `CRSₙ = CRS₀ / ∏_{i<n} CRSᵢ` itself.
//!
//! Size: `4n − 2` elements of `G₁` and `2n − 2` of `G₂`. Verification checks
//! `2n − 1` pairing-product equations, or one batched equation with `2n + 2`
//! pairings ([`verify_batched`]).
//!
//! Indices are 0-based in the code: branch `i` of the paper is `i − 1` here.

use ark_ec::{AffineRepr, CurveGroup, pairing::Pairing};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use ark_std::{UniformRand, Zero, rand::Rng};

use crate::{
    Error,
    crs::{Block, BlockAffine, Crs, Share, Trapdoor, random_share},
    params::DhStatement,
    util::pairing_product_is_zero,
};

/// A proof for an `n`-way disjunction.
#[derive(Clone, Debug, PartialEq, Eq, CanonicalSerialize, CanonicalDeserialize)]
pub struct Proof<E: Pairing> {
    /// Sub-proofs `Πᵢ ∈ G₁²`, one per statement.
    pub pis: Vec<[E::G1Affine; 2]>,
    /// On-the-fly blocks `CRS₁, …, CRSₙ₋₁`.
    pub blocks: Vec<BlockAffine<E>>,
}

impl<E: Pairing> Proof<E> {
    /// Number of disjuncts the proof is for.
    pub fn arity(&self) -> usize {
        self.pis.len()
    }
}

fn simulate_column<E: Pairing>(c: &DhStatement<E>, v: &Share<E>) -> [E::G1; 2] {
    let (x, y) = (c.u1.into_group(), c.u2.into_group());
    [x * v[0] + y * v[2], x * v[1] + y * v[3]]
}

fn assemble<E: Pairing>(cols: Vec<[E::G1; 2]>, blocks: &[Block<E>]) -> Proof<E> {
    let flat: Vec<E::G1> = cols.iter().flatten().copied().collect();
    let flat = E::G1::normalize_batch(&flat);
    Proof {
        pis: flat.chunks_exact(2).map(|c| [c[0], c[1]]).collect(),
        blocks: blocks.iter().map(Block::to_affine).collect(),
    }
}

/// `Prove(crs, (C₁,…,Cₙ), (k, r))` for a witness `r` of statement `k` (0-based).
pub fn prove<E: Pairing, R: Rng + ?Sized>(
    crs: &Crs<E>,
    stmts: &[DhStatement<E>],
    k: usize,
    r: &E::ScalarField,
    rng: &mut R,
) -> Result<Proof<E>, Error> {
    let n = stmts.len();
    if n == 0 {
        return Err(Error::EmptyDisjunction);
    }
    if k >= n {
        return Err(Error::IndexOutOfRange { index: k, len: n });
    }
    if !stmts[k].is_opened_by(&crs.params, r) {
        return Err(Error::InvalidWitness);
    }
    let params = &crs.params;

    // κᵢ for i ≠ k, and the derived block of branch k.
    let shares: Vec<Option<Share<E>>> = (0..n)
        .map(|i| (i != k).then(|| random_share::<E, _>(rng)))
        .collect();
    let mut blocks: Vec<Block<E>> = shares
        .iter()
        .map(|s| match s {
            Some(v) => Block::from_share(params, v),
            None => zero_block::<E>(),
        })
        .collect();
    let others = blocks
        .iter()
        .enumerate()
        .filter(|(i, _)| *i != k)
        .fold(zero_block::<E>(), |acc, (_, b)| acc + *b);
    blocks[k] = crs.crs0.to_group() - others;

    let cols = (0..n)
        .map(|i| match &shares[i] {
            Some(v) => simulate_column(&stmts[i], v),
            None => [blocks[k].g1[0] * r, blocks[k].g1[1] * r],
        })
        .collect();
    Ok(assemble(cols, &blocks[..n - 1]))
}

/// `Sim(crs, γ, (C₁,…,Cₙ))`: samples `κ₁,…,κₙ₋₁` and sets
/// `κₙ = γ − Σ_{i<n} κᵢ`.
pub fn simulate<E: Pairing, R: Rng + ?Sized>(
    crs: &Crs<E>,
    trapdoor: &Trapdoor<E>,
    stmts: &[DhStatement<E>],
    rng: &mut R,
) -> Result<Proof<E>, Error> {
    if stmts.is_empty() {
        return Err(Error::EmptyDisjunction);
    }
    let shares: Vec<Share<E>> = (0..stmts.len() - 1)
        .map(|_| random_share::<E, _>(rng))
        .collect();
    simulate_with_shares(crs, trapdoor, stmts, &shares)
}

/// Simulation with explicit coins `κ₁,…,κₙ₋₁` (used to show that real and
/// simulated proofs coincide for matching coins, Theorem 3.8).
pub fn simulate_with_shares<E: Pairing>(
    crs: &Crs<E>,
    trapdoor: &Trapdoor<E>,
    stmts: &[DhStatement<E>],
    shares: &[Share<E>],
) -> Result<Proof<E>, Error> {
    let n = stmts.len();
    if n == 0 {
        return Err(Error::EmptyDisjunction);
    }
    if shares.len() != n - 1 {
        return Err(Error::LengthMismatch);
    }
    let mut last = trapdoor.0;
    for s in shares {
        for j in 0..4 {
            last[j] -= s[j];
        }
    }
    let blocks: Vec<Block<E>> = shares
        .iter()
        .map(|v| Block::from_share(&crs.params, v))
        .collect();
    let cols = stmts
        .iter()
        .zip(shares.iter().chain(core::iter::once(&last)))
        .map(|(c, v)| simulate_column(c, v))
        .collect();
    Ok(assemble(cols, &blocks))
}

fn zero_block<E: Pairing>() -> Block<E> {
    Block {
        g1: [E::G1::zero(); 2],
        g2: [E::G2::zero(); 2],
    }
}

/// All `n` blocks in `G₂` (projective), the last one derived from `CRS₀`.
fn g2_blocks<E: Pairing>(crs: &Crs<E>, proof: &Proof<E>) -> Vec<[E::G2; 2]> {
    let mut out: Vec<[E::G2; 2]> = proof
        .blocks
        .iter()
        .map(|b| [b.g2[0].into_group(), b.g2[1].into_group()])
        .collect();
    let crs0 = crs.crs0.to_group();
    let last = out
        .iter()
        .fold(crs0.g2, |acc, b| [acc[0] - b[0], acc[1] - b[1]]);
    out.push(last);
    out
}

fn well_formed<E: Pairing>(stmts: &[DhStatement<E>], proof: &Proof<E>) -> bool {
    let n = stmts.len();
    n >= 1 && proof.pis.len() == n && proof.blocks.len() == n - 1
}

/// `Verify`: for every `i ∈ [n]` and `j ∈ [n − 1]`,
///
/// ```text
/// e(Πᵢ₁, g₂) e(Πᵢ₂, h₂)           = e(uᵢ₁, CRSᵢ[3]) e(uᵢ₂, CRSᵢ[4])
/// e(CRSⱼ[1], g₂) e(CRSⱼ[2], h₂)   = e(g₁, CRSⱼ[3]) e(h₁, CRSⱼ[4])
/// ```
pub fn verify<E: Pairing>(crs: &Crs<E>, stmts: &[DhStatement<E>], proof: &Proof<E>) -> bool {
    if !well_formed(stmts, proof) {
        return false;
    }
    let p = &crs.params;
    let (g1, h1) = (p.g1.into_group(), p.h1.into_group());
    let (g2, h2) = (p.g2.into_group(), p.h2.into_group());
    let blocks = g2_blocks(crs, proof);

    let kw_ok = stmts
        .iter()
        .zip(&proof.pis)
        .zip(&blocks)
        .all(|((c, pi), b)| {
            pairing_product_is_zero::<E>(
                [
                    pi[0].into_group(),
                    pi[1].into_group(),
                    -c.u1.into_group(),
                    -c.u2.into_group(),
                ],
                [g2, h2, b[0], b[1]],
            )
        });
    kw_ok
        && proof.blocks.iter().all(|b| {
            pairing_product_is_zero::<E>(
                [b.g1[0].into_group(), b.g1[1].into_group(), -g1, -h1],
                [g2, h2, b.g2[0].into_group(), b.g2[1].into_group()],
            )
        })
}

/// Batched verification: all `2n − 1` equations merged with random weights
/// into one pairing-product equation with `2n + 2` pairings. Accepts an invalid
/// proof with probability at most `1/p`.
pub fn verify_batched<E: Pairing, R: Rng + ?Sized>(
    crs: &Crs<E>,
    stmts: &[DhStatement<E>],
    proof: &Proof<E>,
    rng: &mut R,
) -> bool {
    if !well_formed(stmts, proof) {
        return false;
    }
    let n = stmts.len();
    let rho: Vec<E::ScalarField> = (0..n).map(|_| E::ScalarField::rand(rng)).collect();
    let sigma: Vec<E::ScalarField> = (0..n - 1).map(|_| E::ScalarField::rand(rng)).collect();

    let p = &crs.params;
    let (g1, h1) = (p.g1.into_group(), p.h1.into_group());
    let (g2, h2) = (p.g2.into_group(), p.h2.into_group());
    let blocks = g2_blocks(crs, proof);

    // Left-hand side, grouped by the bases g₂ and h₂.
    let mut lhs = [E::G1::zero(); 2];
    for (pi, w) in proof.pis.iter().zip(&rho) {
        lhs[0] += pi[0] * w;
        lhs[1] += pi[1] * w;
    }
    for (b, s) in proof.blocks.iter().zip(&sigma) {
        lhs[0] += b.g1[0] * s;
        lhs[1] += b.g1[1] * s;
    }

    let mut a = vec![lhs[0], lhs[1]];
    let mut b = vec![g2, h2];
    // Right-hand side, grouped by the bases CRSᵢ[3], CRSᵢ[4].
    for i in 0..n {
        let c = &stmts[i];
        let mut x = c.u1.into_group() * rho[i];
        let mut y = c.u2.into_group() * rho[i];
        if i < n - 1 {
            x += g1 * sigma[i];
            y += h1 * sigma[i];
        }
        a.extend([-x, -y]);
        b.extend(blocks[i]);
    }
    pairing_product_is_zero::<E>(a, b)
}

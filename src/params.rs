//! Public parameters (`Gen_par`) and the Diffie–Hellman language `L_ρ`.
//!
//! The language of §3.2 is
//!
//! ```text
//! L_ρ = { (g₁^r, h₁^r) : r ∈ Z_p },     h₁ = g₁^w,
//! ```
//!
//! a one-dimensional linear subspace of `G₁²`. A word of `G₁²` is a
//! [`DhStatement`].

use ark_ec::{AffineRepr, CurveGroup, PrimeGroup, pairing::Pairing};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use ark_std::{UniformRand, rand::Rng};

/// Public parameters `par = ((g₁, h₁), (g₂, h₂))` with `h₁ = g₁^w`, `h₂ = g₂^a`
/// for discrete logarithms `w`, `a` that nobody keeps.
#[derive(Clone, Copy, Debug, PartialEq, Eq, CanonicalSerialize, CanonicalDeserialize)]
pub struct Params<E: Pairing> {
    /// Generator `g₁` of `G₁`.
    pub g1: E::G1Affine,
    /// `h₁ = g₁^w`; together with `g₁` it defines the language `L_ρ`.
    pub h1: E::G1Affine,
    /// Generator `g₂` of `G₂`.
    pub g2: E::G2Affine,
    /// `h₂ = g₂^a`.
    pub h2: E::G2Affine,
}

impl<E: Pairing> Params<E> {
    /// `Gen_par(λ)`: samples `w, a` and discards them.
    pub fn setup<R: Rng + ?Sized>(rng: &mut R) -> Self {
        let w = E::ScalarField::rand(rng);
        let a = E::ScalarField::rand(rng);
        Self::from_exponents(&w, &a)
    }

    /// Builds the parameters for given exponents. Only useful for tests and
    /// for reproducing the analysis of the paper: knowing `w` breaks nothing in
    /// zero-knowledge, but parameters should normally come from [`Self::setup`].
    pub fn from_exponents(w: &E::ScalarField, a: &E::ScalarField) -> Self {
        let g1 = E::G1::generator();
        let g2 = E::G2::generator();
        Self {
            g1: g1.into_affine(),
            h1: (g1 * w).into_affine(),
            g2: g2.into_affine(),
            h2: (g2 * a).into_affine(),
        }
    }
}

/// A word `C = (u₁, u₂) ∈ G₁²`; it is in `L_ρ` iff `C = (g₁^r, h₁^r)` for some `r`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, CanonicalSerialize, CanonicalDeserialize)]
pub struct DhStatement<E: Pairing> {
    /// First component `u₁`.
    pub u1: E::G1Affine,
    /// Second component `u₂`.
    pub u2: E::G1Affine,
}

impl<E: Pairing> DhStatement<E> {
    /// The true statement `(g₁^r, h₁^r)` with witness `r`.
    pub fn from_witness(params: &Params<E>, r: &E::ScalarField) -> Self {
        let [u1, u2] = <E::G1 as CurveGroup>::normalize_batch(&[
            params.g1.into_group() * r,
            params.h1.into_group() * r,
        ])
        .try_into()
        .expect("two points");
        Self { u1, u2 }
    }

    /// A uniformly random word of `G₁²`; it is outside `L_ρ` except with
    /// probability `1/p`.
    pub fn random<R: Rng + ?Sized>(rng: &mut R) -> Self {
        let [u1, u2] =
            <E::G1 as CurveGroup>::normalize_batch(&[E::G1::rand(rng), E::G1::rand(rng)])
                .try_into()
                .expect("two points");
        Self { u1, u2 }
    }

    /// Returns `true` iff `r` is a witness for this statement.
    pub fn is_opened_by(&self, params: &Params<E>, r: &E::ScalarField) -> bool {
        *self == Self::from_witness(params, r)
    }
}

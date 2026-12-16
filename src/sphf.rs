//! Smooth projective hash functions (App. B.6), their conjunction (§2.2, App. C)
//! and the two-language disjunction over a pairing (§2.1).
//!
//! An SPHF over a language `L ⊆ X` is given by `(HashKG, ProjKG, Hash, ProjHash)`:
//! for a word `C ∈ L` with witness `w`, `Hash(hk, C) = ProjHash(hp, C, w)`
//! (*correctness*), and for `C ∉ L` the value `Hash(hk, C)` is uniform given
//! `hp` (*smoothness*).

use core::ops::Add;

use ark_ec::{AffineRepr, CurveGroup, pairing::Pairing, pairing::PairingOutput};
use ark_std::{UniformRand, Zero, rand::Rng};

/// A smooth projective hash function.
pub trait Sphf {
    /// Elements of the ambient set `X`.
    type Word;
    /// Witnesses for words of `L`.
    type Witness;
    /// Hashing key `hk`.
    type HashKey;
    /// Projection key `hp`.
    type ProjKey;
    /// The hash range `π`, a finite abelian group written additively.
    type Output: Clone + PartialEq + core::fmt::Debug + Zero + Add<Output = Self::Output>;

    /// `HashKG`.
    fn hash_kg<R: Rng + ?Sized>(&self, rng: &mut R) -> Self::HashKey;
    /// `ProjKG`.
    fn proj_kg(&self, hk: &Self::HashKey) -> Self::ProjKey;
    /// `Hash(hk, C)`, defined for every word.
    fn hash(&self, hk: &Self::HashKey, word: &Self::Word) -> Self::Output;
    /// `ProjHash(hp, C, w)`, for words of the language.
    fn proj_hash(
        &self,
        hp: &Self::ProjKey,
        word: &Self::Word,
        witness: &Self::Witness,
    ) -> Self::Output;
}

// ---------------------------------------------------------------------------
// Diffie–Hellman language in one group
// ---------------------------------------------------------------------------

/// KV-SPHF for `L = { (b₀^r, b₁^r) }` in a prime-order group `G`.
///
/// `hk = (λ₀, λ₁)`, `hp = b₀^{λ₀} b₁^{λ₁}`, `Hash = x₀^{λ₀} x₁^{λ₁}`,
/// `ProjHash = hp^r`. Perfectly smooth on `G² \ L`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DhSphf<G: CurveGroup> {
    /// The basis `(b₀, b₁)` spanning the language.
    pub basis: [G; 2],
}

impl<G: CurveGroup> Sphf for DhSphf<G> {
    type Word = [G; 2];
    type Witness = G::ScalarField;
    type HashKey = [G::ScalarField; 2];
    type ProjKey = G;
    type Output = G;

    fn hash_kg<R: Rng + ?Sized>(&self, rng: &mut R) -> Self::HashKey {
        [G::ScalarField::rand(rng), G::ScalarField::rand(rng)]
    }
    fn proj_kg(&self, hk: &Self::HashKey) -> G {
        self.basis[0] * hk[0] + self.basis[1] * hk[1]
    }
    fn hash(&self, hk: &Self::HashKey, word: &[G; 2]) -> G {
        word[0] * hk[0] + word[1] * hk[1]
    }
    fn proj_hash(&self, hp: &G, _word: &[G; 2], r: &G::ScalarField) -> G {
        *hp * r
    }
}

// ---------------------------------------------------------------------------
// Disjunction of a G₁ language and a G₂ language
// ---------------------------------------------------------------------------

/// Witness for the disjunction `C ∈ L₁ ∨ E ∈ L₂`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OrWitness<F> {
    /// `r` with `C = (a₀^r, a₁^r)` in `G₁`.
    Left(F),
    /// `s` with `E = (b₀^s, b₁^s)` in `G₂`.
    Right(F),
}

/// SPHF for `L = (L₁ × G₂²) ∪ (G₁² × L₂)` with `L₁` a DH language in `G₁` and
/// `L₂` a DH language in `G₂`, using the tensor-product (pairing) technique of
/// Abdalla–Benhamouda–Pointcheval for two languages.
///
/// The word `(C, E)` is mapped to `C ⊗ E ∈ G_T^{2×2}`; `L` corresponds to the
/// subspace `Γ₁ ⊗ G₂² + G₁² ⊗ Γ₂`, and `C ⊗ E` lies in it iff `C ∈ L₁` or
/// `E ∈ L₂`. The key is `hk = (α_{ij}) ∈ Z_p^{2×2}` and
///
/// ```text
/// hp₁ⱼ = a₀^{α₀ⱼ} a₁^{α₁ⱼ} ∈ G₁,     hp₂ᵢ = b₀^{αᵢ₀} b₁^{αᵢ₁} ∈ G₂,
/// Hash  = ∏ᵢⱼ e(Cᵢ, Eⱼ)^{αᵢⱼ}
///       = ∏ⱼ e(hp₁ⱼ^r, Eⱼ)    (witness r for C)
///       = ∏ᵢ e(Cᵢ, hp₂ᵢ^s)    (witness s for E).
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OrSphf<E: Pairing> {
    /// Basis `(a₀, a₁)` of `L₁ ⊆ G₁²`.
    pub l1: [E::G1; 2],
    /// Basis `(b₀, b₁)` of `L₂ ⊆ G₂²`.
    pub l2: [E::G2; 2],
}

/// Projection key of [`OrSphf`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OrProjKey<E: Pairing> {
    /// `hp₁ ∈ G₁²`, used with a witness for `C`.
    pub hp1: [E::G1; 2],
    /// `hp₂ ∈ G₂²`, used with a witness for `E`.
    pub hp2: [E::G2; 2],
}

impl<E: Pairing> Sphf for OrSphf<E> {
    type Word = ([E::G1; 2], [E::G2; 2]);
    type Witness = OrWitness<E::ScalarField>;
    type HashKey = [[E::ScalarField; 2]; 2];
    type ProjKey = OrProjKey<E>;
    type Output = PairingOutput<E>;

    fn hash_kg<R: Rng + ?Sized>(&self, rng: &mut R) -> Self::HashKey {
        core::array::from_fn(|_| core::array::from_fn(|_| E::ScalarField::rand(rng)))
    }

    fn proj_kg(&self, a: &Self::HashKey) -> OrProjKey<E> {
        let [a0, a1] = self.l1;
        let [b0, b1] = self.l2;
        OrProjKey {
            hp1: core::array::from_fn(|j| a0 * a[0][j] + a1 * a[1][j]),
            hp2: core::array::from_fn(|i| b0 * a[i][0] + b1 * a[i][1]),
        }
    }

    fn hash(&self, a: &Self::HashKey, (c, e): &Self::Word) -> PairingOutput<E> {
        // ∏ⱼ e(∏ᵢ Cᵢ^{αᵢⱼ}, Eⱼ): two pairings.
        let left: [E::G1; 2] = core::array::from_fn(|j| c[0] * a[0][j] + c[1] * a[1][j]);
        E::multi_pairing(left.map(|x| x.into_affine()), e.map(|x| x.into_affine()))
    }

    fn proj_hash(
        &self,
        hp: &OrProjKey<E>,
        (c, e): &Self::Word,
        w: &Self::Witness,
    ) -> PairingOutput<E> {
        match w {
            OrWitness::Left(r) => E::multi_pairing(
                hp.hp1.map(|x| (x * r).into_affine()),
                e.map(|x| x.into_affine()),
            ),
            OrWitness::Right(s) => E::multi_pairing(
                c.map(|x| x.into_affine()),
                hp.hp2.map(|x| (x * s).into_affine()),
            ),
        }
    }
}

/// Maps a `G₂` hash value into `G_T` by pairing with a fixed `G₁` element,
/// so that SPHFs with ranges `G₂` and `G_T` can be combined. The map
/// `x ↦ e(g₁, x)` is an isomorphism, so smoothness is preserved.
pub fn lift_g2<E: Pairing>(g1: &E::G1Affine, x: &E::G2) -> PairingOutput<E> {
    E::pairing(g1.into_group(), *x)
}

// ---------------------------------------------------------------------------
// Conjunction
// ---------------------------------------------------------------------------

/// Conjunction of SPHFs with a common range (§2.2, App. C):
/// `Hash = Hash₁ ⊕ … ⊕ Hashₙ`, `ProjHash = ProjHash₁ ⊕ … ⊕ ProjHashₙ`, with
/// independently sampled keys.
///
/// The conjunction is perfectly correct if every component is (Theorem 2.2),
/// and perfectly smooth at `(C₁, …, Cₙ)` as soon as *one* component is smooth
/// at its word (Theorem 2.4).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Conjunction<S> {
    /// The component SPHFs.
    pub components: Vec<S>,
}

impl<S: Sphf> Sphf for Conjunction<S> {
    type Word = Vec<S::Word>;
    type Witness = Vec<S::Witness>;
    type HashKey = Vec<S::HashKey>;
    type ProjKey = Vec<S::ProjKey>;
    type Output = S::Output;

    fn hash_kg<R: Rng + ?Sized>(&self, rng: &mut R) -> Self::HashKey {
        self.components.iter().map(|s| s.hash_kg(rng)).collect()
    }
    fn proj_kg(&self, hk: &Self::HashKey) -> Self::ProjKey {
        self.components
            .iter()
            .zip(hk)
            .map(|(s, k)| s.proj_kg(k))
            .collect()
    }
    fn hash(&self, hk: &Self::HashKey, word: &Self::Word) -> S::Output {
        assert_eq!(word.len(), self.components.len(), "word length");
        self.components
            .iter()
            .zip(hk)
            .zip(word)
            .fold(S::Output::zero(), |acc, ((s, k), c)| acc + s.hash(k, c))
    }
    fn proj_hash(&self, hp: &Self::ProjKey, word: &Self::Word, w: &Self::Witness) -> S::Output {
        assert_eq!(word.len(), self.components.len(), "word length");
        assert_eq!(w.len(), self.components.len(), "witness length");
        self.components
            .iter()
            .zip(hp)
            .zip(word)
            .zip(w)
            .fold(S::Output::zero(), |acc, (((s, k), c), wi)| {
                acc + s.proj_hash(k, c, wi)
            })
    }
}

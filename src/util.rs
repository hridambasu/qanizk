//! Small internal helpers.

use ark_ec::{CurveGroup, pairing::Pairing};
use ark_std::Zero;

/// Checks `Σ e(aᵢ, bᵢ) = 0` in `G_T` with one multi-Miller loop and one final
/// exponentiation.
pub(crate) fn pairing_product_is_zero<E: Pairing>(
    a: impl IntoIterator<Item = E::G1>,
    b: impl IntoIterator<Item = E::G2>,
) -> bool {
    let a: Vec<E::G1> = a.into_iter().collect();
    let b: Vec<E::G2> = b.into_iter().collect();
    let a = E::G1::normalize_batch(&a);
    let b = E::G2::normalize_batch(&b);
    E::multi_pairing(a, b).is_zero()
}

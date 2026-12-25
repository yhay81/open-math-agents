import Mathlib

/-!
# Laudenbach-Poenaru Conjugation Identity, Orientation Sign, and Gluing Cosets

Source: https://mathoverflow.net/q/390803 (question body and comments).

The question analyzes Laudenbach and Poenaru's 1972 paper "A Note on
4-Dimensional Handlebodies" (extending diffeomorphisms of `#^k(S¹×S²)` over
`♮^k(S¹×B³)`), sets `h = β⁻¹ φ⁻¹ α`, reduces to orientation-preservation of
`β H₁ h α⁻¹ = β H₁ β⁻¹ φ⁻¹`, and notes (comment C2) that the diffeomorphism
type of the glued 4-manifold depends only on the coset of the gluing
diffeomorphism modulo those that extend over one factor.

We formalize the exact group-theoretic identities underlying these arguments:
1. Conjugation rewrite in any group `G`: for `h = β⁻¹ * φ⁻¹ * α`,
   `β * H₁ * h * α⁻¹ = β * H₁ * β⁻¹ * φ⁻¹`.
2. Orientation-character invariance: for any homomorphism `ori : G →* ℤˣ`,
   `ori (β * H₁ * h * α⁻¹) = ori H₁ * ori φ`; hence whenever `ori φ = 1`
   (orientation-preserving `φ`), `ori (β * H₁ * h * α⁻¹) = 1 ↔ ori H₁ = 1`.
   Moreover, if `ori H₁ = 1` and `ori φ = 1`, then `β * H₁ * h * α⁻¹ ∈ ori.ker`.
3. Gluing-coset equivalence modulo the extendable subgroup `E ≤ G`:
   for `φ₁, φ₂ : G`, `(φ₁⁻¹ * φ₂ ∈ E) ↔ (φ₁ : G ⧸ E) = (φ₂ : G ⧸ E)`, and
   replacing `φ` by `φ * e` for any `e ∈ E` leaves its left coset unchanged.

Not stated: 4-dimensional handlebody topology, Laudenbach-Poenaru's Lemma 1 and
Lemma 2, and diffeomorphism classification of `#^g(S¹×S³)`.

Credit: @yhay81
-/

namespace OMA.S_mo_390803

universe u

theorem main : ∀ (G : Type u) [Group G] (ori : G →* ℤˣ) (E : Subgroup G) (α β φ H₁ φ₁ φ₂ e : G), (β * H₁ * (β⁻¹ * φ⁻¹ * α) * α⁻¹ = β * H₁ * β⁻¹ * φ⁻¹) ∧ (ori (β * H₁ * (β⁻¹ * φ⁻¹ * α) * α⁻¹) = ori H₁ * ori φ) ∧ (ori φ = 1 → (ori (β * H₁ * (β⁻¹ * φ⁻¹ * α) * α⁻¹) = 1 ↔ ori H₁ = 1)) ∧ (ori H₁ = 1 → ori φ = 1 → β * H₁ * (β⁻¹ * φ⁻¹ * α) * α⁻¹ ∈ ori.ker) ∧ ((φ₁⁻¹ * φ₂ ∈ E) ↔ ((φ₁ : G ⧸ E) = (φ₂ : G ⧸ E))) ∧ (e ∈ E → ((φ * e : G) : G ⧸ E) = (φ : G ⧸ E)) := by sorry

end OMA.S_mo_390803

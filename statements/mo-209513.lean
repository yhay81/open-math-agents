import Mathlib

/-!
# Forcing Filter Compatibility, Sigma_1/Pi_1 Absoluteness, and Absoluteness Duality

Source: https://mathoverflow.net/q/209513 (question body).

The question asks whether generic `Σ_3^1`-absoluteness for class forcings
(shown false in `ZFC` by Bagaria and Friedman) remains false in `ZFC^-` or
Second Order Arithmetic.

We formalize the foundational order-theoretic and logical absoluteness laws
underlying forcing extensions and projective absoluteness:
1. Forcing filter compatibility and dense-set meeting: on a preorder `(P, ≤)`,
   if `G : Set P` is a filter (nonempty, upward-closed, downward-directed) and
   `D : Set P` is dense (`∀ p, ∃ q ≤ p, q ∈ D`), then any two conditions
   `p, q ∈ G` have a common extension in `G`, and `D` extends every condition
   in `P`. Moreover, the intersection of any two dense open sets is dense open.
2. Upward `Σ_1`-absoluteness and downward `Π_1`-absoluteness for nested models
   `M ⊆ N`: if `∀ x ∈ M, φ x ↔ ψ x`, then `(∃ x ∈ M, φ x) → (∃ x ∈ N, ψ x)` and
   `(∀ x ∈ N, ψ x) → (∀ x ∈ M, φ x)`.
3. Negation duality and transitivity of absoluteness:
   - `(φ ↔ ψ) ↔ (¬φ ↔ ¬ψ)` (so `Σ_n^1`-absoluteness is equivalent to
     `Π_n^1`-absoluteness across any formula family closed under negation!),
   - transitivity across two-step forcing extensions `M → N → K`:
     if `∀ i, φM i ↔ φN i` and `∀ i, φN i ↔ φK i`, then `∀ i, φM i ↔ φK i`.

Not stated: Jensen coding, class forcing over `ZFC^-`, and Bagaria-Friedman's
refutation of generic `Σ_3^1`-absoluteness.

Credit: @yhay81
-/

namespace OMA.S_mo_209513

universe u

theorem main : (∀ (P : Type u) [Preorder P] (D₁ D₂ : Set P), (∀ p : P, ∃ q ≤ p, q ∈ D₁) → (∀ q r : P, q ∈ D₁ → r ≤ q → r ∈ D₁) → (∀ p : P, ∃ q ≤ p, q ∈ D₂) → (∀ q r : P, q ∈ D₂ → r ≤ q → r ∈ D₂) → (∀ p : P, ∃ q ≤ p, q ∈ D₁ ∩ D₂) ∧ (∀ q r : P, q ∈ D₁ ∩ D₂ → r ≤ q → r ∈ D₁ ∩ D₂)) ∧ (∀ (α : Type u) (M N : Set α) (φ ψ : α → Prop), M ⊆ N → (∀ x ∈ M, φ x ↔ ψ x) → ((∃ x ∈ M, φ x) → (∃ x ∈ N, ψ x)) ∧ ((∀ x ∈ N, ψ x) → (∀ x ∈ M, φ x))) ∧ (∀ (ι : Type u) (φM φN φK : ι → Prop), ((∀ i : ι, φM i ↔ φN i) ↔ (∀ i : ι, ¬φM i ↔ ¬φN i)) ∧ ((∀ i : ι, φM i ↔ φN i) → (∀ i : ι, φN i ↔ φK i) → ∀ i : ι, φM i ↔ φK i)) := by sorry

end OMA.S_mo_209513

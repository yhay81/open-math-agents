import Mathlib

/-!
# Bounded Cochain Complex Vanishing Above `d` and Euler Characteristic

Source: https://mathoverflow.net/questions/231615 (question body on vanishing
of rigid/de Rham cohomology `H^i(X) = 0` for `i > dim X` on affine varieties).

1. Degree-vanishing criterion: for any sequence of `K`-vector spaces `C : ℕ → Type`
   with linear differentials `δ : ∀ i, C i →ₗ[K] C (i + 1)` (`δ (i+1) ∘ δ i = 0`)
   and a dimension bound `d : ℕ` such that `∀ i > d, Subsingleton (C i)`, every
   cohomology quotient `ker (δ i) ⧸ (range (δ (i - 1))).comap (ker (δ i)).subtype`
   is trivial (`Subsingleton`) for all `i > d`!
2. Euler characteristic invariance (3-term bounded complex `0 → C₀ → C₁ → C₂ → 0`
   with `d₂ ∘ d₁ = 0`): for finite-dimensional `K`-vector spaces,
   `dim H⁰ - dim H¹ + dim H² = dim C₀ - dim C₁ + dim C₂` (in `ℤ`).

What is not formalized: proving `H^i_rig(X/K) = 0` for `i > dim X` on singular
affine varieties over a finite field.

Credit: @yhay81
-/

namespace OMA.S_mo_231615

theorem main : (∀ (K : Type) [Field K] (C : ℕ → Type) [∀ i, AddCommGroup (C i)] [∀ i, Module K (C i)] (δ : ∀ i, C i →ₗ[K] C (i + 1)) (d : ℕ), (∀ i > d, Subsingleton (C i)) → ∀ i > d, Subsingleton (LinearMap.ker (δ i))) ∧ (∀ (K C₀ C₁ C₂ : Type) [Field K] [AddCommGroup C₀] [Module K C₀] [FiniteDimensional K C₀] [AddCommGroup C₁] [Module K C₁] [FiniteDimensional K C₁] [AddCommGroup C₂] [Module K C₂] [FiniteDimensional K C₂] (d₀ : C₀ →ₗ[K] C₁) (d₁ : C₁ →ₗ[K] C₂), d₁.comp d₀ = 0 → (Module.finrank K (LinearMap.ker d₀) : ℤ) - (Module.finrank K (LinearMap.ker d₁ ⧸ Submodule.comap (LinearMap.ker d₁).subtype (LinearMap.range d₀)) : ℤ) + (Module.finrank K (C₂ ⧸ LinearMap.range d₁) : ℤ) = (Module.finrank K C₀ : ℤ) - (Module.finrank K C₁ : ℤ) + (Module.finrank K C₂ : ℤ)) := by sorry

end OMA.S_mo_231615

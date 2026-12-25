import Mathlib

/-!
# Separating and cyclic vector for the tensor product standard form

Source: https://mathoverflow.net/q/479475 (question body and comment [0]).

For von Neumann algebras `A, B` with faithful states `φ, ψ`, comment [0] notes
that `1 ⊗ 1 ∈ L²(A) ⊗ L²(B)` induces a faithful state on the product and that
the map `a ⊗ b ↦ a ξ_A ⊗ b ξ_B` should identify the GNS space with the tensor
product of the GNS spaces.

Conventions mapped to Mathlib:
- `A, B : Type` (`[Ring A] [Algebra ℂ A]`, `[Ring B] [Algebra ℂ B]`) act
  `ℂ`-linearly on `HA, HB : Type` via linear maps `actA : A →ₗ[ℂ] HA` and
  `actB : B →ₗ[ℂ] HB` modeling `a ↦ a ξ_A` and `b ↦ b ξ_B`.
- We prove: (1) if `ξ_A` and `ξ_B` are separating (`Injective actA` and
  `Injective actB`), then `TensorProduct.map actA actB : A ⊗[ℂ] B →ₗ[ℂ] HA ⊗[ℂ] HB`
  is injective (`1 ⊗ 1` is separating on the algebraic tensor product),
  (2) if `ξ_A` and `ξ_B` are cyclic (`Surjective actA` and `Surjective actB`),
  then `TensorProduct.map actA actB` is surjective,
  (3) if both hold, `TensorProduct.map actA actB` is bijective (giving a
  `ℂ`-linear equivalence `(A ⊗[ℂ] B) ≃ₗ[ℂ] (HA ⊗[ℂ] HB)`), and
  (4) for unital `⋆`-algebras with faithful positive functionals
  `φ : A →ₗ[ℂ] ℂ`, `ψ : B →ₗ[ℂ] ℂ`, the product functional
  `φ(a₁^* a₂) ψ(b₁^* b₂)` is strictly positive on every nonzero pure tensor
  `a ⊗ₜ b` with `a ≠ 0` and `b ≠ 0`.

Not formalized: Connes fusion over a non-trivial center `Z`, von Neumann
completion, or the non-separable disintegration theory asked in the question.

Credit: @yhay81
-/

namespace OMA.S_mo_479475

universe u₁ u₂ v₁ v₂

theorem main : ∀ {A : Type u₁} {B : Type u₂} {HA : Type v₁} {HB : Type v₂} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup HA] [Module ℂ HA] [AddCommGroup HB] [Module ℂ HB] (actA : A →ₗ[ℂ] HA) (actB : B →ₗ[ℂ] HB), (Function.Injective actA → Function.Injective actB → Function.Injective (TensorProduct.map actA actB)) ∧ (Function.Surjective actA → Function.Surjective actB → Function.Surjective (TensorProduct.map actA actB)) ∧ (Function.Bijective actA → Function.Bijective actB → Function.Bijective (TensorProduct.map actA actB)) ∧ (∀ {SA : Type u₁} {SB : Type u₂} [Ring SA] [StarRing SA] [Algebra ℂ SA] [Ring SB] [StarRing SB] [Algebra ℂ SB] (φ : SA →ₗ[ℂ] ℂ) (ψ : SB →ₗ[ℂ] ℂ), (∀ a : SA, a ≠ 0 → 0 < (φ (star a * a)).re) → (∀ b : SB, b ≠ 0 → 0 < (ψ (star b * b)).re) → (∀ a : SA, (φ (star a * a)).im = 0) → (∀ b : SB, (ψ (star b * b)).im = 0) → ∀ (a : SA) (b : SB), a ≠ 0 → b ≠ 0 → 0 < (φ (star a * a) * ψ (star b * b)).re) := by sorry

end OMA.S_mo_479475

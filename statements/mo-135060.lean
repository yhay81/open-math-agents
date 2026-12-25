import Mathlib

/-!
# Integrable Connections: Flatness Equivalence `d₁ ∘ d₀ = 0` and Gauge Invariance

Source: https://mathoverflow.net/questions/135060 (question body on the de Rham
complex `DR(ℱ, ∇)` of an integrable connection `∇ : ℱ → ℱ ⊗ Ω¹_X`).

1. Algebraic curvature equivalence: for any commutative ring `R`, `R`-module `M`,
   and pair of endomorphisms `∇₁, ∇₂ : Module.End R M` (covariant derivatives
   along commuting derivations), define the 2D de Rham differentials
   `d₀ m := (∇₁ m, ∇₂ m)` and `d₁ (a, b) := ∇₁ b - ∇₂ a`. Then
   `d₁ ∘ₗ d₀ = 0` **if and only if** the curvature vanishes (`∇₁ * ∇₂ = ∇₂ * ∇₁`).
2. Gauge invariance of integrability: conjugating `(∇₁, ∇₂)` by any linear
   automorphism `g : M ≃ₗ[R] M` (`∇ᵢ' := g ∘ₗ ∇ᵢ ∘ₗ g⁻¹`) preserves flatness and
   intertwines the twisted de Rham differentials (`g ∘ d₁ = d₁' ∘ (g × g)` and
   `d₀' ∘ g = (g × g) ∘ d₀`).

What is not formalized: Grothendieck–Deligne's comparison theorem between
algebraic and analytic hypercohomology for regular singular connections.

Credit: @yhay81
-/

namespace OMA.S_mo_135060

theorem main : ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (D₁ D₂ : Module.End R M), let d₀ : M →ₗ[R] (M × M) := { toFun := fun m ↦ (D₁ m, D₂ m), map_add' := fun a b ↦ Prod.ext (map_add D₁ a b) (map_add D₂ a b), map_smul' := fun r a ↦ Prod.ext (map_smul D₁ r a) (map_smul D₂ r a) }; let d₁ : (M × M) →ₗ[R] M := { toFun := fun ab ↦ D₁ ab.2 - D₂ ab.1, map_add' := fun a b ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel, map_smul' := fun r a ↦ by simp [map_smul, smul_sub] }; (d₁.comp d₀ = 0 ↔ D₁ * D₂ = D₂ * D₁) ∧ (∀ g : M ≃ₗ[R] M, let D₁' : Module.End R M := g.toLinearMap.comp (D₁.comp g.symm.toLinearMap); let D₂' : Module.End R M := g.toLinearMap.comp (D₂.comp g.symm.toLinearMap); (D₁ * D₂ = D₂ * D₁ → D₁' * D₂' = D₂' * D₁') ∧ (∀ m : M, (D₁' (g m), D₂' (g m)) = (g (D₁ m), g (D₂ m))) ∧ (∀ a b : M, D₁' (g b) - D₂' (g a) = g (D₁ b - D₂ a))) := by sorry

end OMA.S_mo_135060

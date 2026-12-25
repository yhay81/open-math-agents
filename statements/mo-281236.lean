import Mathlib

/-!
# Arakelov Green Functions vs Néron Functions: Constant Shift and Normalization

Source: https://mathoverflow.net/questions/281236 (question body comparing
Green functions and Néron functions in Arakelov intersection theory).

1. Uniqueness of normalized Green/Néron functions: let `F` be a real vector
   space of functions on a curve `X` containing a nonzero constant vector
   `one : F`, equipped with a linear normalization functional `I : F →ₗ[ℝ] ℝ`
   with `I one = 1` (modeling `f ↦ ∫_X f dμ` for a probability volume form `μ`)
   and a linear Laplacian operator `Δ : F →ₗ[ℝ] W` whose kernel is precisely the
   constants `ℝ · one` (`∀ h, Δ h = 0 ↔ ∃ c : ℝ, h = c • one`). Then:
   - Any two functions `g₁, g₂ : F` with `Δ g₁ = Δ g₂` differ by a unique
     constant (`∃! c : ℝ, g₁ - g₂ = c • one`).
   - If additionally `I g₁ = 0` and `I g₂ = 0`, then `g₁ = g₂` (the Arakelov
     normalization selects a **unique** Green function!).
   - Every `g : F` admits a unique constant shift `g - c • one` satisfying
     `Δ (g - c • one) = Δ g` and `I (g - c • one) = 0` (namely `c = I g`).

What is not formalized: constructing harmonic Green functions on compact
Riemann surfaces or proving the Hodge index theorem for arithmetic surfaces.

Credit: @yhay81
-/

namespace OMA.S_mo_281236

theorem main : ∀ (F W : Type) [AddCommGroup F] [Module ℝ F] [AddCommGroup W] [Module ℝ W] (one : F) (I : F →ₗ[ℝ] ℝ) (Δ : F →ₗ[ℝ] W), I one = 1 → (∀ h : F, Δ h = 0 ↔ ∃ c : ℝ, h = c • one) → (∀ g₁ g₂ : F, Δ g₁ = Δ g₂ → ∃! c : ℝ, g₁ - g₂ = c • one) ∧ (∀ g₁ g₂ : F, Δ g₁ = Δ g₂ → I g₁ = 0 → I g₂ = 0 → g₁ = g₂) ∧ (∀ g : F, ∃! c : ℝ, Δ (g - c • one) = Δ g ∧ I (g - c • one) = 0) := by sorry

end OMA.S_mo_281236

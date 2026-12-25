import Mathlib

/-!
# Legendre Elliptic Family `j`-Invariant `S₃`-Symmetry and Flatness Over a PID

Source: https://mathoverflow.net/questions/72446 (question body discussing
flat families of nodal curves with non-constant `j`-invariant in char `p`).

1. Legendre `j`-invariant `j(λ) := 256 * (λ² - λ + 1)³ / (λ² * (λ - 1)²)`:
   over any field `K` and `λ ∈ K` with `λ ≠ 0` and `λ ≠ 1`, `j` is invariant
   under both `S₃`-generators `λ ↦ 1 - λ` and `λ ↦ λ⁻¹` (non-constant when
   `char K ≠ 2`, and `6`-to-`1` generically on `ℙ¹ \ {0, 1, ∞}`).
2. Flatness over a PID (the algebraic base condition for a curve family over a
   smooth 1-dimensional char-`p` base): for any PID `R` and `R`-module `M`,
   `Module.Flat R M ↔ Module.IsTorsionFree R M`.

What is not formalized: defining a characteristic-`p` analogue of `C^∞`-fiber
bundles for proper morphisms of algebraic varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_72446

theorem main : (∀ (K : Type) [Field K], let j : K → K := fun t ↦ 256 * (t ^ 2 - t + 1) ^ 3 / (t ^ 2 * (t - 1) ^ 2); ∀ t : K, t ≠ 0 → t ≠ 1 → j (1 - t) = j t ∧ j t⁻¹ = j t) ∧ (∀ (R M : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M], Module.Flat R M ↔ Module.IsTorsionFree R M) := by sorry

end OMA.S_mo_72446

import Mathlib

/-!
# Variational Hodge Classes vs Hodge Classes: Flat-Section Containment

Source: https://mathoverflow.net/questions/286774 (question body comparing the
Variational Hodge Conjecture and the Hodge Conjecture for families).

1. Flat-section submodule lattice: for any field `K`, `K`-vector spaces `V, W`,
   Gauss–Manin connection `D : V →ₗ[K] W`, Hodge subspace `F : Submodule K V`
   (`F^p ∩ V_ℚ`), and algebraic/rational locus `Q : Submodule K V`, let
   `V_var := F ⊓ LinearMap.ker D` and `V_H := F ⊓ Q`:
   - If `ker D ≤ Q` (flat sections remain rational/Hodge), then `V_var ≤ V_H`
     and `finrank V_var ≤ finrank V_H`.
   - If `ker D = Q` (constant variation), then `V_var = V_H`.
   - For any two families with `F₁ ≤ F₂` and `ker D₁ = ker D₂`,
     `V_var(1) ≤ V_var(2)`.
2. Dimension bounds: when `V` is finite-dimensional,
   `finrank (F ⊓ ker D) + finrank (F ⊔ ker D) = finrank F + finrank (ker D)`.

What is not formalized: the Hodge conjecture or the variational Hodge
conjecture for families of smooth projective varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_286774

theorem main : ∀ (K V W : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup W] [Module K W] (D : V →ₗ[K] W) (F Q : Submodule K V), (LinearMap.ker D ≤ Q → F ⊓ LinearMap.ker D ≤ F ⊓ Q ∧ Module.finrank K ↥(F ⊓ LinearMap.ker D) ≤ Module.finrank K ↥(F ⊓ Q)) ∧ (LinearMap.ker D = Q → F ⊓ LinearMap.ker D = F ⊓ Q) ∧ Module.finrank K ↥(F ⊓ LinearMap.ker D) + Module.finrank K ↥(F ⊔ LinearMap.ker D) = Module.finrank K ↥F + Module.finrank K ↥(LinearMap.ker D) := by sorry

end OMA.S_mo_286774

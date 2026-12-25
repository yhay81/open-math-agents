import Mathlib

/-!
# Multiple Principal Polarizations: Skew Congruence and Positive-Definite Trace

Source: https://mathoverflow.net/questions/306864 (question body on abelian
varieties carrying several non-isomorphic principal polarizations).

1. Lattice action on principal polarizations: if `M ∈ M_{2g}(ℤ)` is a unimodular
   skew-symmetric matrix (`Mᵀ = -M`, `|det M| = 1`, modeling a principal
   polarization on `H₁(A, ℤ)`), then for every `P : GL (Fin (2 * g)) ℤ`, the
   congruent matrix `Pᵀ M P` is again skew-symmetric and unimodular
   (`(Pᵀ M P)ᵀ = -(Pᵀ M P)`, `|det(Pᵀ M P)| = 1`). Moreover, polarized
   automorphisms `{P | Pᵀ M P = M}` form a subgroup (`Sp(M)`).
2. Rosati trace positivity: for any symmetric positive-definite matrix
   `H : Matrix (Fin n) (Fin n) ℝ` (`∀ v ≠ 0, 0 < v ⬝ᵥ H *ᵥ v`) and any nonzero
   matrix `f : Matrix (Fin n) (Fin n) ℝ`, `0 < (fᵀ * H * f).trace` (modeling
   positivity of the Rosati involution `tr(f† f) > 0`).

What is not formalized: classifying non-isomorphic principal polarizations on
simple abelian varieties or enumerating superspecial genus-3 curves.

Credit: @yhay81
-/

namespace OMA.S_mo_306864

theorem main : (∀ (g : ℕ) (M : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ), M.transpose = -M → |M.det| = 1 → (∀ P : Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ, (P.val.transpose * M * P.val).transpose = -(P.val.transpose * M * P.val) ∧ |(P.val.transpose * M * P.val).det| = 1) ∧ ((1 : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ).transpose * M * 1 = M ∧ (∀ P Q : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ, P.transpose * M * P = M → Q.transpose * M * Q = M → (P * Q).transpose * M * (P * Q) = M))) ∧ (∀ (n : ℕ) (H f : Matrix (Fin n) (Fin n) ℝ), (∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (H.mulVec v)) → f ≠ 0 → 0 < (f.transpose * H * f).trace) := by sorry

end OMA.S_mo_306864

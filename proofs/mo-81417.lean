import OMAStatements.S_mo_81417
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_81417.main := by
  intro N hN
  have hNq : (N : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hN
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hNq]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hNq]
  · intro a b c d hdet
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
        field_simp [hNq] <;> ring
    · rw [Matrix.det_fin_two] at hdet ⊢
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at hdet ⊢
      calc (1 + N * a) * (1 + N * d) - b * (N ^ 2 * c)
          = (1 + N * a) * (1 + N * d) - N * b * (N * c) := by ring
        _ = 1 := hdet
    · exact ⟨c, rfl⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hNq] <;> ring

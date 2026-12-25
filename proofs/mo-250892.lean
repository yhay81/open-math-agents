import OMAStatements.S_mo_250892
import Mathlib

open OMA.S_mo_250892 in
theorem OMA.solution : type_of% @OMA.S_mo_250892.main := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, Q]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, Q, A]
  · rw [Matrix.trace, Fin.sum_univ_four]
    simp [Q]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, D] <;> norm_num

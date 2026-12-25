import OMAStatements.S_mo_67586
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_67586.main := by
  rintro A B rfl rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try decide)
    <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two] <;> decide)

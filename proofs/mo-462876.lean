import OMAStatements.S_mo_462876
import Mathlib

open OMA.S_mo_462876 in
theorem OMA.solution : type_of% @OMA.S_mo_462876.main := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  · rw [Matrix.charpoly, Matrix.det_fin_two]
    simp [Matrix.charmatrix, A, Polynomial.C_ofNat]
    ring

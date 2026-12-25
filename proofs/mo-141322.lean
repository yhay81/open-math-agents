import OMAStatements.S_mo_141322
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_141322.main := by
  intro a x
  constructor
  · rw [Matrix.det_fin_three]
    simp [Matrix.scalar, OMA.S_mo_141322.M, OMA.S_mo_141322.w]
    ring
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.scalar, OMA.S_mo_141322.M, OMA.S_mo_141322.w, Matrix.det_fin_three,
      Matrix.submatrix_apply, Fin.succAbove]
    ring

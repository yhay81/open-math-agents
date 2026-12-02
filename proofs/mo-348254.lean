import OMAStatements.S_mo_348254
import Mathlib

/-!
Proof of mo-348254. The determinant of a Hermitian matrix is the product of its eigenvalues: Matrix.IsHermitian.det_eq_prod_eigenvalues.
-/

open OMA.S_mo_348254

theorem OMA.solution : type_of% @OMA.S_mo_348254.main := by
  intro n A hA
  exact hA.det_eq_prod_eigenvalues

import OMAStatements.S_mo_311566
import Mathlib

/-!
A direct application of the corresponding Mathlib theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_311566.main := by
  exact fun n k => MvPolynomial.mul_esymm_eq_sum (Fin n) ℚ k

import OMAStatements.S_mo_427079
import Mathlib

/-!
A direct application of the corresponding Mathlib theorems (Lagrange, Dirichlet, Fermat).
-/

theorem OMA.solution : type_of% @OMA.S_mo_427079.main := by
  exact fun _ _ _ ha n => Nat.forall_exists_prime_gt_and_eq_mod ha n

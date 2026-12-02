import OMAStatements.S_mo_450922
import Mathlib

-- Mathlib's `catalan_eq_centralBinom_div`.

namespace OMA.Proof_mo_450922

theorem main_proof : ∀ n : ℕ, catalan n = n.centralBinom / (n + 1) :=
  fun n => catalan_eq_centralBinom_div n

end OMA.Proof_mo_450922

open OMA.Proof_mo_450922 in
theorem OMA.solution : type_of% @OMA.S_mo_450922.main := main_proof

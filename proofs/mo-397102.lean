import OMAStatements.S_mo_397102
import Mathlib

namespace OMA.P_mo_397102

open OMA.S_mo_397102

lemma sum_abs_le_two_mul_length (moves : List ℤ)
    (hm : ∀ d ∈ moves, d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2) :
    -moves.sum ≤ 2 * (moves.length : ℤ) := by
  induction moves with
  | nil => simp
  | cons d ds ih =>
    have hd : d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 := hm d List.mem_cons_self
    have hds := ih fun x hx => hm x (List.mem_cons_of_mem d hx)
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega

end OMA.P_mo_397102

open OMA.P_mo_397102 OMA.S_mo_397102 in
theorem OMA.solution : type_of% @OMA.S_mo_397102.main := by
  intro R _ a b c n moves
  refine ⟨by unfold foxTri; ring,
    by unfold foxTri; ring,
    by unfold foxTri; ring,
    ⟨by decide, by decide, by decide, by decide⟩,
    ?_,
    by norm_num⟩
  intro hm hsum
  have h := sum_abs_le_two_mul_length moves hm
  omega

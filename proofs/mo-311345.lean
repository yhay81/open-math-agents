import OMAStatements.S_mo_311345
import Mathlib

open OMA.S_mo_311345 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_311345.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [P, Finset.sum_range_succ, Nat.choose]

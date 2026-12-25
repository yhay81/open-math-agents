import OMAStatements.S_mo_431405
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431405.main := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro a b _ hb
    rw [one_pow, zero_pow (by omega), sub_zero]
  · intro a b ha _ hb
    rw [zero_pow (by omega), hb.neg_one_pow]
    norm_num

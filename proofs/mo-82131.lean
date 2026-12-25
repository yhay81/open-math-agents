import OMAStatements.S_mo_82131
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_82131.main := by
  refine ⟨⟨by norm_num, by norm_num, ?_⟩, by decide, ?_⟩
  · rw [bernoulli_two]; norm_num
  · intro g n hg hn
    apply div_neg_of_neg_of_pos
    · have : (2 : ℚ) ≤ (g : ℚ) := by exact_mod_cast hg
      linarith
    · exact_mod_cast hn

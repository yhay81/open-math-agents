import OMAStatements.S_mo_446552
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_446552.main := by
  intro n x hn hx
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ?_ ?_ ?_
  · exact ⟨_, ⟨x, hx⟩, rfl⟩
  · rintro _ ⟨⟨y, hy⟩, rfl⟩
    dsimp only
    by_cases hyx : y ≤ x
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      nlinarith
    · push Not at hyx
      rw [abs_of_neg (sub_neg.mpr hyx)]
      nlinarith
  · intro w hw
    exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, by simpa using hw⟩

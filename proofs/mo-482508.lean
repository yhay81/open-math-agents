import OMAStatements.S_mo_482508
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_482508.main := by
  intro K _ a b c hdet hne
  constructor
  · by_cases hb : b ≠ 0
    · refine ⟨b, -a, 0, 1, by simp [hb], by ring, ?_, by ring, by ring⟩
      linear_combination hdet
    · push Not at hb
      subst hb
      have ha : a = 0 := by simpa using hdet
      subst ha
      have hc : c ≠ 0 := by simpa using hne
      exact ⟨0, c, 1, 0, by simp [hc], by ring, by ring, by ring, by ring⟩
  · intro t ht hdet2
    have htc : t * c = 0 := by linear_combination hdet2 - hdet
    have hc : c = 0 := (mul_eq_zero.mp htc).resolve_left ht
    subst hc
    exact ⟨by simpa using hdet, rfl⟩

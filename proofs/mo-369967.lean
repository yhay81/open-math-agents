import OMAStatements.S_mo_369967
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369967.main := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro g hg
    dsimp only
    have hpos : (0 : ℚ) < (g : ℚ) + 1 := by positivity
    constructor
    · constructor
      · intro hlt
        have h1 : (12 : ℚ) / ((g : ℚ) + 1) < 1 / 2 := by linarith
        rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℚ) < 2)] at h1
        have h2 : (23 : ℚ) < (g : ℚ) := by linarith
        have h3 : 23 < g := by exact_mod_cast h2
        omega
      · intro h24
        have h24' : (24 : ℚ) ≤ (g : ℚ) := by exact_mod_cast h24
        have h1 : (12 : ℚ) / ((g : ℚ) + 1) < 1 / 2 := by
          rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℚ) < 2)]
          linarith
        linarith
    · constructor
      · intro heq
        have h1 : (12 : ℚ) / ((g : ℚ) + 1) = 1 / 2 := by linarith
        rw [div_eq_div_iff hpos.ne' (by norm_num : (2 : ℚ) ≠ 0)] at h1
        have h2 : (g : ℚ) = 23 := by linarith
        exact_mod_cast h2
      · rintro rfl; norm_num
  · intro a b hb
    constructor
    · constructor <;> intro h <;> linarith
    · field_simp [hb.ne']; ring

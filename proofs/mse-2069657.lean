import OMAStatements.S_mse_2069657
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2069657.main := by
  constructor
  · intro a j hne heq
    have hjne : j ≠ 0 := by
      intro h0; rw [h0, zero_div] at heq
      exact one_div_ne_zero hne heq
    have hj : j = 432 / (a * (1 - a)) := by
      field_simp [hne] at heq ⊢; linarith
    rw [hj]
    have ha : a ≠ 0 := fun h => hne (by simp [h])
    have h1a : 1 - a ≠ 0 := fun h => hne (by simp [h])
    field_simp [ha, h1a]
    ring
  · intro k hk
    have hdisc : 0 ≤ 4 * k ^ 2 - 1728 ^ 2 := by nlinarith
    have hsq : Real.sqrt (4 * k ^ 2 - 1728 ^ 2) ^ 2 = 4 * k ^ 2 - 1728 ^ 2 := Real.sq_sqrt hdisc
    have hdpos : 0 < OMA.S_mse_2069657.d k := by
      simp only [OMA.S_mse_2069657.d]
      have hlt : Real.sqrt (4 * k ^ 2 - 1728 ^ 2) < -2 * k := by
        rw [Real.sqrt_lt' (by linarith)]; nlinarith
      exact div_pos (by linarith) (by norm_num)
    have hquad : (OMA.S_mse_2069657.d k) ^ 2 + (k / 432) * OMA.S_mse_2069657.d k + 1 = 0 := by
      simp only [OMA.S_mse_2069657.d]
      have halg : (-(2 * k + Real.sqrt (4 * k ^ 2 - 1728 ^ 2)) / 1728) ^ 2 +
          k / 432 * (-(2 * k + Real.sqrt (4 * k ^ 2 - 1728 ^ 2)) / 1728) + 1 =
          (Real.sqrt (4 * k ^ 2 - 1728 ^ 2) ^ 2 - (4 * k ^ 2 - 1728 ^ 2)) / 1728 ^ 2 := by ring
      rw [halg, hsq]; ring
    refine ⟨hdpos, hquad, ?_⟩
    have hdne : OMA.S_mse_2069657.d k ≠ 0 := ne_of_gt hdpos
    field_simp [hdne]
    linarith

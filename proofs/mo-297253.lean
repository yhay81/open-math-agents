import OMAStatements.S_mo_297253

open OMA.S_mo_297253

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297253.main) := by
  intro h
  let E : ℝ × ℝ := (0, 1)
  have hEff : IsEffective E := ⟨0, 1, le_rfl, zero_le_one, by simp [E]⟩
  have hNe : E ≠ (0, 0) := by
    intro h0
    have := congrArg Prod.snd h0
    norm_num [E] at this
  have hE2 : inter E E = -1 := by
    norm_num [inter, E]
  have hHL : SatisfiesHardLefschetz E := by
    refine ⟨Function.bijective_id, ?_⟩
    have hcup : cupDeg2 E = fun c : ℂ => -c := by
      funext c
      simp [cupDeg2, hE2]
    rw [hcup]
    exact Function.Involutive.bijective neg_involutive
  have hPos := h E hEff hNe hHL
  have hgt : (0 : ℝ) < -1 := by
    rw [← hE2]
    exact hPos.1
  norm_num at hgt
  exact not_lt.mpr zero_le_one hgt

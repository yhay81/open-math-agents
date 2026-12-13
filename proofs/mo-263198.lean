import OMAStatements.S_mo_263198

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263198.main) := by
  intro hmain
  let A : NNReal → ENNReal := fun m => if m ≤ 1 then 0 else ⊤
  have hmono : Monotone A := by
    intro a b hab
    simp only [A]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact zero_le
    · exact absurd (hab.trans hb) ha
    · exact le_rfl
  have hleft : ∀ x : NNReal, Filter.Tendsto A (nhdsWithin x (Set.Iio x)) (nhds (A x)) := by
    intro x
    by_cases hx : x ≤ 1
    · have hAx : A x = 0 := if_pos hx
      rw [hAx]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (if_pos (le_of_lt (lt_of_lt_of_le hy hx))).symm
    · have hx1 : (1 : NNReal) < x := lt_of_not_ge hx
      have hAx : A x = ⊤ := if_neg hx
      rw [hAx]
      refine tendsto_const_nhds.congr' ?_
      have hmem : Set.Ioi (1 : NNReal) ∈ nhdsWithin x (Set.Iio x) :=
        nhdsWithin_le_nhds (Ioi_mem_nhds hx1)
      filter_upwards [hmem] with y hy
      exact (if_neg (not_le_of_gt hy)).symm
  have hfin : ∃ ε : NNReal, 0 < ε ∧ A ε < ⊤ :=
    ⟨1, zero_lt_one, by simp [A]⟩
  obtain ⟨m₀, _, hlt, hge⟩ := hmain A hmono hleft hfin
  by_cases hm₀ : m₀ ≤ (1 : ENNReal)
  · have h1 := hge 1 hm₀
    simp [A] at h1
  · have hm1 : (1 : ENNReal) < m₀ := lt_of_not_ge hm₀
    rcases m₀ with _ | r
    · have h2 := hlt 2 (ENNReal.coe_lt_top)
      have hA2 : A 2 = ⊤ := if_neg (by norm_num)
      rw [hA2] at h2
      exact lt_irrefl ⊤ h2
    · have hr : (1 : NNReal) < r := ENNReal.coe_lt_coe.mp hm1
      obtain ⟨m, hm1', hmr⟩ := exists_between hr
      have hm_lt : (m : ENNReal) < (r : ENNReal) := ENNReal.coe_lt_coe.mpr hmr
      have hAm := hlt m hm_lt
      have hAeq : A m = ⊤ := if_neg (not_le_of_gt hm1')
      rw [hAeq] at hAm
      exact lt_irrefl ⊤ hAm

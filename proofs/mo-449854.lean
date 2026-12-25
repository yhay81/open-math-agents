import OMAStatements.S_mo_449854
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_449854.main := by
  intro R _ h a b ha hab
  have hopen : IsOpen (OMA.S_mo_449854.U h a b) := by
    have h1 : IsOpen {p : ℝ × R | p.1 ∈ Set.Ioo a b} :=
      isOpen_Ioo.preimage continuous_fst
    have h2 : IsOpen {p : ℝ × R | ‖h.symm p.2‖ < p.1} :=
      isOpen_lt (continuous_norm.comp (h.symm.continuous.comp continuous_snd)) continuous_fst
    exact h1.inter h2
  have hfib : ∀ t ∈ Set.Ioo a b,
      {x : R | (t, x) ∈ OMA.S_mo_449854.U h a b} = h '' Metric.ball (0 : Fin 4 → ℝ) t ∧
      IsOpen {x : R | (t, x) ∈ OMA.S_mo_449854.U h a b} ∧
      ({x : R | (t, x) ∈ OMA.S_mo_449854.U h a b}).Nonempty := by
    intro t ht
    have heq : {x : R | (t, x) ∈ OMA.S_mo_449854.U h a b} = h '' Metric.ball (0 : Fin 4 → ℝ) t := by
      ext x
      simp only [OMA.S_mo_449854.U, Set.mem_ofPred_eq, ht, true_and, Set.mem_image, Metric.mem_ball, dist_zero_right]
      constructor
      · intro hx; exact ⟨h.symm x, hx, h.apply_symm_apply x⟩
      · rintro ⟨y, hy, rfl⟩; simpa using hy
    refine ⟨heq, ?_, ?_⟩
    · rw [heq]; exact h.isOpenMap _ Metric.isOpen_ball
    · refine ⟨h 0, ?_⟩
      rw [heq]
      exact ⟨0, by simp [show 0 < t by linarith [ht.1]], rfl⟩
  have hcontr : ContractibleSpace (OMA.S_mo_449854.U h a b) := by
    let t0 : ℝ := (a + b) / 2
    have ht0 : t0 ∈ Set.Ioo a b := ⟨by dsimp [t0]; linarith, by dsimp [t0]; linarith⟩
    have ht0_pos : 0 < t0 := by linarith [ht0.1]
    let base : OMA.S_mo_449854.U h a b := ⟨(t0, h 0), ⟨ht0, by simpa using ht0_pos⟩⟩
    have hmem : ∀ (s : unitInterval) (p : OMA.S_mo_449854.U h a b),
        ((1 - (s : ℝ)) * p.1.1 + (s : ℝ) * t0, h ((1 - (s : ℝ)) • h.symm p.1.2)) ∈
          OMA.S_mo_449854.U h a b := by
      intro s p
      have hs0 : 0 ≤ (s : ℝ) := s.2.1
      have hs1 : (s : ℝ) ≤ 1 := s.2.2
      have h1s : 0 ≤ 1 - (s : ℝ) := by linarith
      have ht_gt : a < (1 - (s : ℝ)) * p.1.1 + (s : ℝ) * t0 := by
        by_cases hsz : (s : ℝ) = 0
        · rw [hsz]; linarith [p.2.1.1]
        · have hspos : 0 < (s : ℝ) := lt_of_le_of_ne hs0 (Ne.symm hsz)
          nlinarith [p.2.1.1, ht0.1]
      have ht_lt : (1 - (s : ℝ)) * p.1.1 + (s : ℝ) * t0 < b := by
        by_cases hsz : (s : ℝ) = 0
        · rw [hsz]; linarith [p.2.1.2]
        · have hspos : 0 < (s : ℝ) := lt_of_le_of_ne hs0 (Ne.symm hsz)
          nlinarith [p.2.1.2, ht0.2]
      refine ⟨⟨ht_gt, ht_lt⟩, ?_⟩
      rw [h.symm_apply_apply, norm_smul, Real.norm_of_nonneg h1s]
      have hnorm_lt : ‖h.symm p.1.2‖ < p.1.1 := p.2.2
      by_cases hsz : (s : ℝ) = 0
      · rw [hsz]; simpa using hnorm_lt
      · have hspos : 0 < (s : ℝ) := lt_of_le_of_ne hs0 (Ne.symm hsz)
        nlinarith [norm_nonneg (h.symm p.1.2)]
    refine ⟨⟨ContinuousMap.const _ (), ContinuousMap.const _ base, ⟨{
      toFun := fun sp ↦ ⟨((1 - (unitInterval.symm sp.1 : ℝ)) * sp.2.1.1 + (unitInterval.symm sp.1 : ℝ) * t0,
        h ((1 - (unitInterval.symm sp.1 : ℝ)) • h.symm sp.2.1.2)), hmem (unitInterval.symm sp.1) sp.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        refine Continuous.prodMk ?_ ?_
        · fun_prop
        · exact h.continuous.comp ((continuous_const.sub (continuous_subtype_val.comp (unitInterval.continuous_symm.comp continuous_fst))).smul
            (h.symm.continuous.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))
      map_zero_left := fun p ↦ by
        apply Subtype.ext
        simp [base]
      map_one_left := fun p ↦ by
        apply Subtype.ext
        simp
    }⟩, ⟨ContinuousMap.Homotopy.refl _⟩⟩⟩
  exact ⟨hopen, hfib, hcontr⟩

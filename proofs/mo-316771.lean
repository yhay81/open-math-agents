import OMAStatements.S_mo_316771

open OMA.S_mo_316771 Filter Topology UpperHalfPlane

theorem OMA.solution : type_of% @OMA.S_mo_316771.main := by
  have hpos : ∀ τ : UpperHalfPlane, 0 < faltingsMetric τ := fun τ =>
    mul_pos (norm_pos_iff.mpr (ModularForm.discriminant_ne_zero τ)) (pow_pos τ.im_pos 6)
  have hinv : ∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (τ : UpperHalfPlane),
      faltingsMetric (γ • τ) = faltingsMetric τ := by
    intro γ τ
    let g := Matrix.SpecialLinearGroup.mapGL ℝ γ
    have hdet : g.1.det = 1 := by
      have hm : g.1 = (Int.castRingHom ℝ).mapMatrix γ.1 := by
        ext i j; simp [g, Matrix.SpecialLinearGroup.mapGL]
      rw [hm, ← RingHom.map_det, γ.2, map_one]
    have hσ : ∀ z : ℂ, UpperHalfPlane.σ g z = z := fun z => by
      simp [UpperHalfPlane.σ, hdet]
    have hslash : ModularForm.discriminant (g • τ) *
        (UpperHalfPlane.denom g τ) ^ (-12 : ℤ) = ModularForm.discriminant τ := by
      have h := congrFun (CuspForm.discriminant.slash_action_eq' g ⟨γ, rfl⟩) τ
      simpa [ModularForm.SL_slash_apply, CuspForm.discriminant, ModularForm.slash_def,
        hdet, hσ] using h
    have hd_ne : UpperHalfPlane.denom g τ ≠ 0 := UpperHalfPlane.denom_ne_zero g τ
    have hdelta : ModularForm.discriminant (g • τ) =
        ModularForm.discriminant τ * (UpperHalfPlane.denom g τ) ^ 12 := by
      have hmul := congrArg (· * (UpperHalfPlane.denom g τ) ^ (12 : ℤ)) hslash
      simp only [mul_assoc, ← zpow_add₀ hd_ne, neg_add_cancel, zpow_zero, mul_one] at hmul
      simpa [zpow_natCast] using hmul
    have him : (g • τ).im = τ.im / ‖UpperHalfPlane.denom g τ‖ ^ 2 := by
      have h := UpperHalfPlane.im_smul_eq_div_normSq g τ
      simpa [hdet, Complex.normSq_eq_norm_sq] using h
    have hsmul_eq : γ • τ = g • τ := rfl
    unfold faltingsMetric
    rw [hsmul_eq, hdelta, norm_mul, norm_pow, him, div_pow, ← pow_mul]
    have hdn_ne : ‖UpperHalfPlane.denom g τ‖ ≠ 0 := norm_ne_zero_iff.mpr hd_ne
    field_simp [hdn_ne]
  have hcusp : Tendsto (fun τ : UpperHalfPlane =>
      ‖ModularForm.discriminant τ‖ * Real.exp (2 * Real.pi * τ.im))
      atImInfty (𝓝 1) := by
    have h1 := ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow.norm
    rw [norm_one] at h1
    refine h1.congr fun τ => ?_
    rw [ModularForm.discriminant_eq_q_prod, norm_mul]
    have hq_norm : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ = Real.exp (-2 * Real.pi * τ.im) := by
      simp [Function.Periodic.qParam, Complex.norm_exp]
    rw [hq_norm, mul_right_comm, ← Real.exp_add]
    simp
  have hterm : Tendsto (fun τ : UpperHalfPlane =>
      hFinfty τ - 2 * Real.pi * τ.im / 12 + (1 / 2) * Real.log τ.im)
      atImInfty (𝓝 0) := by
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hcusp
    rw [Real.log_one] at hlog
    have hmul := hlog.const_mul (-(1 / 12 : ℝ))
    rw [mul_zero] at hmul
    refine hmul.congr fun τ => ?_
    dsimp only [Function.comp_def]
    unfold hFinfty faltingsMetric
    have hdn : ‖ModularForm.discriminant τ‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (ModularForm.discriminant_ne_zero τ)
    have him_pos : 0 < τ.im := τ.im_pos
    rw [Real.log_mul hdn (pow_pos him_pos 6).ne', Real.log_pow,
      Real.log_mul hdn (Real.exp_pos _).ne', Real.log_exp]
    push_cast
    ring
  refine ⟨hinv, hpos, hcusp, hterm, ?_⟩
  intro C
  have hlog_top : ∀ᶠ τ : UpperHalfPlane in atImInfty,
      2 * (C + 1) < Real.log τ.im := by
    have hev : ∀ᶠ y : ℝ in atTop, 2 * (C + 1) < Real.log y :=
      Real.tendsto_log_atTop.eventually_gt_atTop _
    exact (UpperHalfPlane.atImInfty_mem _).mpr <| by
      obtain ⟨M, hM⟩ := eventually_atTop.mp hev
      exact ⟨M, fun τ hτ => hM τ.im hτ⟩
  have hbd : ∀ᶠ τ : UpperHalfPlane in atImInfty,
      |hFinfty τ - 2 * Real.pi * τ.im / 12 + (1 / 2) * Real.log τ.im| < 1 := by
    have h := hterm.eventually (Metric.ball_mem_nhds 0 one_pos)
    exact h.mono fun τ hτ => by simpa [Real.dist_eq] using hτ
  filter_upwards [hlog_top, hbd] with τ hlog h1
  have habs := abs_lt.mp h1
  calc C < -(hFinfty τ - 2 * Real.pi * τ.im / 12) := by linarith
    _ ≤ |hFinfty τ - 2 * Real.pi * τ.im / 12| := neg_le_abs _

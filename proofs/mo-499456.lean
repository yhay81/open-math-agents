import OMAStatements.S_mo_499456
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open OMA.S_mo_499456

theorem OMA.solution : type_of% @OMA.S_mo_499456.main := by
  intro A _ _ _ πInv Ω πHat hπInv hΩ hπHat hπInv0 hπHat0
  let F : ℝ → ℝ → A := fun s t => πInv s t * Ω s t * πHat s t
  have hF_cont : Continuous (Function.uncurry F) := by
    have h1 : Continuous (fun p : ℝ × ℝ => πInv p.1 p.2 * Ω p.1 p.2 * πHat p.1 p.2) :=
      (hπInv.mul hΩ).mul hπHat
    exact h1
  have hF0 : F 0 0 = Ω 0 0 := by
    simp [F, hπInv0, hπHat0]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  have hcont0 : ContinuousAt (Function.uncurry F) (0, 0) := hF_cont.continuousAt
  rcases Metric.continuousAt_iff.mp hcont0 (δ / 2) (by linarith) with ⟨η, hη, hball⟩
  refine ⟨η, hη, ?_⟩
  intro ε hε_pos hε_lt
  have hε0 : 0 < ε := hε_pos
  have hε_lt' : ε < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0] at hε_lt
    exact hε_lt
  have hF_bound : ∀ s ∈ Set.Icc (0 : ℝ) ε, ∀ t ∈ Set.Icc (0 : ℝ) ε,
      ‖F s t - F 0 0‖ ≤ δ / 2 := by
    intro s hs t ht
    have hdist : dist (s, t) (0, 0) < η := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        abs_of_nonneg hs.1, abs_of_nonneg ht.1]
      exact max_lt (hs.2.trans_lt hε_lt') (ht.2.trans_lt hε_lt')
    have hlt := hball hdist
    rw [dist_eq_norm] at hlt
    exact hlt.le
  have hsub_inner : ∀ s : ℝ,
      (∫ t in (0 : ℝ)..ε, F s t) - ε • F 0 0 = ∫ t in (0 : ℝ)..ε, (F s t - F 0 0) := by
    intro s
    have hconst : (∫ _ in (0 : ℝ)..ε, F 0 0) = ε • F 0 0 := by
      simp [intervalIntegral.integral_const]
    rw [← hconst, ← intervalIntegral.integral_sub]
    · exact (hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 ε
    · exact continuous_const.intervalIntegrable 0 ε
  have hsub_outer :
      (∫ s in (0 : ℝ)..ε, ∫ t in (0 : ℝ)..ε, F s t) - (ε ^ 2) • F 0 0 =
        ∫ s in (0 : ℝ)..ε, ∫ t in (0 : ℝ)..ε, (F s t - F 0 0) := by
    have hconst : (∫ _ in (0 : ℝ)..ε, ε • F 0 0) = (ε ^ 2) • F 0 0 := by
      rw [intervalIntegral.integral_const, sub_zero, smul_smul, sq]
    have hint1 : IntervalIntegrable (fun s => ∫ t in (0 : ℝ)..ε, F s t)
        MeasureTheory.volume 0 ε :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := MeasureTheory.volume) hF_cont 0 ε).intervalIntegrable 0 ε
    have hint2 : IntervalIntegrable (fun _ : ℝ => ε • F 0 0) MeasureTheory.volume 0 ε :=
      continuous_const.intervalIntegrable 0 ε
    rw [← hconst, ← intervalIntegral.integral_sub hint1 hint2]
    congr 1
    ext s
    exact hsub_inner s
  have hinner_norm : ∀ s ∈ Set.uIoc (0 : ℝ) ε,
      ‖∫ t in (0 : ℝ)..ε, (F s t - F 0 0)‖ ≤ (δ / 2) * ε := by
    intro s hs
    rw [Set.uIoc_of_le hε0.le] at hs
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := ε)
      (C := δ / 2) (f := fun t => F s t - F 0 0) (fun t ht => by
        rw [Set.uIoc_of_le hε0.le] at ht
        exact hF_bound s ⟨hs.1.le, hs.2⟩ t ⟨ht.1.le, ht.2⟩)
    rw [sub_zero, abs_of_pos hε0] at hle
    exact hle
  have houter_norm :
      ‖∫ s in (0 : ℝ)..ε, ∫ t in (0 : ℝ)..ε, (F s t - F 0 0)‖ ≤ (δ / 2) * ε ^ 2 := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := ε)
      (C := (δ / 2) * ε) (f := fun s => ∫ t in (0 : ℝ)..ε, (F s t - F 0 0)) hinner_norm
    rw [sub_zero, abs_of_pos hε0] at hle
    linarith
  rw [dist_eq_norm, ← hF0]
  have hrewrite : (ε ^ 2)⁻¹ • (∫ s in (0 : ℝ)..ε, ∫ t in (0 : ℝ)..ε, F s t) - F 0 0 =
      (ε ^ 2)⁻¹ • ((∫ s in (0 : ℝ)..ε, ∫ t in (0 : ℝ)..ε, F s t) - (ε ^ 2) • F 0 0) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hε0.ne'), one_smul]
  rw [hrewrite, hsub_outer, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg ε))]
  have hbound : (ε ^ 2)⁻¹ * ‖∫ s in (0 : ℝ)..ε, ∫ t in (0 : ℝ)..ε, (F s t - F 0 0)‖ ≤ δ / 2 := by
    calc (ε ^ 2)⁻¹ * ‖∫ s in (0 : ℝ)..ε, ∫ t in (0 : ℝ)..ε, (F s t - F 0 0)‖
        ≤ (ε ^ 2)⁻¹ * ((δ / 2) * ε ^ 2) :=
          mul_le_mul_of_nonneg_left houter_norm (inv_nonneg.mpr (sq_nonneg ε))
      _ = δ / 2 := by field_simp [hε0.ne']
  linarith

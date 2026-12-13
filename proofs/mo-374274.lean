import OMAStatements.S_mo_374274
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_374274.main := by
  have hint_eq : ∀ (a b : ℝ) (g : ℝ → ℝ), a ≤ b →
      (∀ x : ℝ, x ∉ Set.Icc a b → g x = 0) →
      (∫ x : ℝ, g x) = ∫ x in a..b, g x := by
    intro a b g hab hsupp
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Locally finite mass
    intro R M hR hM φ _ hsupp hbound
    have hIcc : ∀ x : ℝ, x ∉ Set.Icc (-R) R → φ x = 0 := by
      intro x hx
      apply hsupp
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [hint_eq (-R) R φ (by linarith) hIcc]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R) (C := M)
      (f := φ) (fun x _ => by simpa [Real.norm_eq_abs] using hbound x)
    have habs : |R - -R| = 2 * R := by
      rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by linarith)]
    rw [Real.norm_eq_abs, habs, mul_comm] at hle
    exact hle
  · -- (2) Boundary vanishes
    intro R hR f hdiff hcont hsupp
    have hderiv_zero : ∀ x : ℝ, x ∉ Set.Icc (-R) R → deriv f x = 0 := by
      intro x hx
      have hopen : ∀ᶠ y in nhds x, f y = 0 := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with h1 | h2
        · filter_upwards [Iio_mem_nhds h1] with y hy
          rw [Set.mem_Iio] at hy
          apply hsupp
          rw [abs_of_neg (by linarith)]; linarith
        · filter_upwards [Ioi_mem_nhds h2] with y hy
          rw [Set.mem_Ioi] at hy
          apply hsupp
          rw [abs_of_pos (by linarith)]; linarith
      have hfx : deriv f x = deriv (fun _ : ℝ => (0 : ℝ)) x :=
        Filter.EventuallyEq.deriv_eq hopen
      rw [hfx, deriv_const]
    rw [hint_eq (-R) R (deriv f) (by linarith) hderiv_zero]
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hdiff x) (hcont.intervalIntegrable (-R) R)]
    have hR0 : f R = 0 := hsupp R (by rw [abs_of_pos hR])
    have hmR0 : f (-R) = 0 := hsupp (-R) (by rw [abs_neg, abs_of_pos hR])
    rw [hR0, hmR0, sub_self]
  · -- (3) Non-compact support
    intro K hK
    rcases hK.isBounded.subset_closedBall (0 : ℝ) with ⟨M₀, hM₀⟩
    let M : ℝ := max M₀ 0
    have hM_nonneg : 0 ≤ M := le_max_right _ _
    have hKM : ∀ x ∈ K, |x| ≤ M := fun x hx => by
      have h := hM₀ hx
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h
      exact le_trans h (le_max_left _ _)
    let φ : ℝ → ℝ := fun x => max 0 (1 - |x - (M + 2)|)
    refine ⟨φ, ?_, ?_, ?_, ?_⟩
    · exact continuous_const.max (continuous_const.sub ((continuous_id.sub continuous_const).abs))
    · refine ⟨M + 3, fun x hx => ?_⟩
      dsimp only [φ]
      apply max_eq_left
      have h1 : 1 ≤ |x - (M + 2)| := by
        rcases le_or_gt 0 x with hxp | hxn
        · rw [abs_of_nonneg hxp] at hx
          rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_neg hxn] at hx
          rw [abs_of_neg (by linarith)]; linarith
      linarith
    · intro x hx
      have hxM : |x| ≤ M := hKM x hx
      have hxle : x ≤ M := le_trans (le_abs_self x) hxM
      dsimp only [φ]
      apply max_eq_left
      rw [abs_of_neg (by linarith)]
      linarith
    · have hsupp : ∀ x : ℝ, x ∉ Set.Icc (M + 1) (M + 3) → φ x = 0 := by
        intro x hx
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
        dsimp only [φ]
        apply max_eq_left
        rcases hx with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      rw [hint_eq (M + 1) (M + 3) φ (by linarith) hsupp]
      have hcont_φ : Continuous φ :=
        continuous_const.max (continuous_const.sub ((continuous_id.sub continuous_const).abs))
      have hpos : 0 < ∫ x in (M + 1)..(M + 3), φ x :=
        intervalIntegral.integral_pos (by linarith) hcont_φ.continuousOn
          (fun x _ => le_max_left 0 _)
          ⟨M + 2, ⟨by linarith, by linarith⟩, by
            dsimp only [φ]
            norm_num⟩
      exact ne_of_gt hpos

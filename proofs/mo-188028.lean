import OMAStatements.S_mo_188028
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set Filter Topology MeasureTheory intervalIntegral

private lemma hasDerivAt_abs_rpow_div {p : ℝ} (hp : 1 < p) (r : ℝ) :
    HasDerivAt (fun y : ℝ => |y| ^ p / p) (|r| ^ (p - 2) * r) r := by
  have hp_pos : 0 < p := by linarith
  have hp_ne : p ≠ 0 := ne_of_gt hp_pos
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hev : (fun y : ℝ => |y| ^ p / p) =ᶠ[𝓝 r] fun y => (-y) ^ p / p := by
      filter_upwards [gt_mem_nhds hr] with y hy
      rw [abs_of_neg hy]
    have hneg : HasDerivAt (fun y : ℝ => -y) (-1) r := hasDerivAt_neg r
    have hpow : HasDerivAt (fun y : ℝ => (-y) ^ p) (p * (-r) ^ (p - 1) * (-1)) r :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (neg_pos.mpr hr)))).comp r hneg
    have hdiv := hpow.div_const p
    have hval : |r| ^ (p - 2) * r = p * (-r) ^ (p - 1) * (-1) / p := by
      rw [abs_of_neg hr]
      have hsub : (-r) ^ (p - 1) = (-r) ^ (p - 2) * (-r) := by
        have : p - 1 = (p - 2) + 1 := by ring
        rw [this, Real.rpow_add (neg_pos.mpr hr), Real.rpow_one]
      rw [hsub]
      field_simp [hp_ne]
    rw [hval]
    exact hdiv.congr_of_eventuallyEq hev
  · simp only [abs_zero, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun t : ℝ => |t| ^ (p - 1) / p) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun u : ℝ => u ^ (p - 1)) (𝓝 0) (𝓝 0) := by
        have hcont := Real.continuous_rpow_const (show (0 : ℝ) ≤ p - 1 by linarith)
        simpa [Real.zero_rpow (show p - 1 ≠ 0 by linarith)] using
          (hcont.continuousAt (x := (0 : ℝ))).tendsto
      simpa [zero_div] using (h2.comp h1).div_const p
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_ne : t ≠ 0 := ht
    have htabs_pos : 0 < |t| := abs_pos.mpr ht_ne
    simp only [zero_add, abs_zero, Real.zero_rpow hp_ne, zero_div, sub_zero, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_inv, abs_div, abs_of_pos hp_pos,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) p)]
    have hpow : |t| ^ p = |t| * |t| ^ (p - 1) := by
      have : p = 1 + (p - 1) := by ring
      conv_lhs => rw [this, Real.rpow_add htabs_pos, Real.rpow_one]
    rw [hpow]
    have hne : |t| ≠ 0 := ne_of_gt htabs_pos
    field_simp [hne, hp_ne]
    exact le_rfl
  · have hev : (fun y : ℝ => |y| ^ p / p) =ᶠ[𝓝 r] fun y => y ^ p / p := by
      filter_upwards [lt_mem_nhds hr] with y hy
      rw [abs_of_pos hy]
    have hpow : HasDerivAt (fun y : ℝ => y ^ p) (p * r ^ (p - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hr))
    have hdiv := hpow.div_const p
    have hval : |r| ^ (p - 2) * r = p * r ^ (p - 1) / p := by
      rw [abs_of_pos hr]
      have hsub : r ^ (p - 1) = r ^ (p - 2) * r := by
        have : p - 1 = (p - 2) + 1 := by ring
        rw [this, Real.rpow_add hr, Real.rpow_one]
      rw [hsub]
      field_simp [hp_ne]
    rw [hval]
    exact hdiv.congr_of_eventuallyEq hev

private lemma continuous_pLapFlux {p : ℝ} (hp : 1 < p) :
    Continuous (fun r : ℝ => |r| ^ (p - 2) * r) := by
  rw [continuous_iff_continuousAt]
  intro r
  rcases eq_or_ne r 0 with rfl | hr
  · rw [ContinuousAt, abs_zero, mul_zero]
    have hlim : Tendsto (fun t : ℝ => |t| ^ (p - 1)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => |t|) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto
      have h2 : Tendsto (fun u : ℝ => u ^ (p - 1)) (𝓝 0) (𝓝 0) := by
        have hcont := Real.continuous_rpow_const (show (0 : ℝ) ≤ p - 1 by linarith)
        simpa [Real.zero_rpow (show p - 1 ≠ 0 by linarith)] using
          (hcont.continuousAt (x := (0 : ℝ))).tendsto
      exact h2.comp h1
    refine squeeze_zero_norm (fun t => ?_) hlim
    by_cases ht : t = 0
    · subst ht; simp [Real.zero_rpow (show p - 1 ≠ 0 by linarith)]
    · have hpos : 0 < |t| := abs_pos.mpr ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) (p - 2))]
      have hpow : |t| ^ (p - 2) * |t| = |t| ^ (p - 1) := by
        have : p - 1 = (p - 2) + 1 := by ring
        rw [this, Real.rpow_add hpos, Real.rpow_one]
      exact le_of_eq hpow
  · have hcont_pow : ContinuousAt (fun t : ℝ => |t| ^ (p - 2)) r :=
      (Real.continuousAt_rpow_const |r| (p - 2) (Or.inl (abs_ne_zero.mpr hr))).comp
        continuous_abs.continuousAt
    exact hcont_pow.mul continuousAt_id

theorem OMA.solution : type_of% @OMA.S_mo_188028.main := by
  intro p L T ux uxt ut f hp hL hT hux_cont huxt_cont hut_cont hf_cont huxt hweak
  have hp_pos : 0 < p := by linarith
  let J : ℝ → ℝ := fun t => (1 / p) * ∫ x in (0 : ℝ)..L, |ux t x| ^ p
  -- Step 1: Derivative of J(t) via Leibniz rule
  have hJ_deriv : ∀ t : ℝ,
      HasDerivAt J (∫ x in (0 : ℝ)..L, |ux t x| ^ (p - 2) * ux t x * uxt t x) t := by
    intro t
    let F : ℝ → ℝ → ℝ := fun s x => |ux s x| ^ p / p
    let F' : ℝ → ℝ → ℝ := fun s x => |ux s x| ^ (p - 2) * ux s x * uxt s x
    have hF_cont : Continuous (fun q : ℝ × ℝ => F q.1 q.2) := by
      have hpow : Continuous (fun q : ℝ × ℝ => |ux q.1 q.2| ^ p) :=
        (Real.continuous_rpow_const (le_of_lt hp_pos)).comp (continuous_abs.comp hux_cont)
      exact hpow.div_const p
    have hF'_cont : Continuous (fun q : ℝ × ℝ => F' q.1 q.2) :=
      ((continuous_pLapFlux hp).comp hux_cont).mul huxt_cont
    have hcomp : IsCompact (Icc (t - 1) (t + 1) ×ˢ Icc (0 : ℝ) L) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hF'_cont.continuousOn
    have hs : Icc (t - 1) (t + 1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
    have hleib := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (bound := fun _ => C) (μ := volume) (a := (0 : ℝ)) (b := L)
      hs
      (Filter.Eventually.of_forall fun s =>
        (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 L)
      ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x hx s hs' => by
        have hx' : x ∈ Icc (0 : ℝ) L := by
          rw [uIoc_of_le (le_of_lt hL)] at hx
          exact ⟨le_of_lt hx.1, hx.2⟩
        exact hC (s, x) ⟨hs', hx'⟩)
      (continuous_const.intervalIntegrable 0 L)
      (Filter.Eventually.of_forall fun x _ s _ =>
        by simpa [F, F', Function.comp_def] using
          (hasDerivAt_abs_rpow_div hp (ux s x)).comp s (huxt s x))).2
    have hJ_eq : J = fun s => ∫ x in (0 : ℝ)..L, F s x := by
      ext s
      simp only [J, F, div_eq_inv_mul, intervalIntegral.integral_const_mul, mul_one]
    rw [hJ_eq]
    exact hleib
  -- Step 2: Pointwise-in-t energy inequality via Young's inequality
  have hpoint : ∀ t : ℝ,
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..L, (ut t x) ^ 2) +
        (∫ x in (0 : ℝ)..L, |ux t x| ^ (p - 2) * ux t x * uxt t x) ≤
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..L, (f t x) ^ 2) := by
    intro t
    have hut_t : Continuous (fun x => ut t x) := hut_cont.comp (continuous_const.prodMk continuous_id)
    have hf_t : Continuous (fun x => f t x) := hf_cont.comp (continuous_const.prodMk continuous_id)
    have hyoung : (∫ x in (0 : ℝ)..L, f t x * ut t x) ≤
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..L, (f t x) ^ 2) +
          (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..L, (ut t x) ^ 2) := by
      have h1 : IntervalIntegrable (fun x => (1 / 2 : ℝ) * (f t x) ^ 2) volume 0 L :=
        (by fun_prop : Continuous _).intervalIntegrable 0 L
      have h2 : IntervalIntegrable (fun x => (1 / 2 : ℝ) * (ut t x) ^ 2) volume 0 L :=
        (by fun_prop : Continuous _).intervalIntegrable 0 L
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add h1 h2]
      refine intervalIntegral.integral_mono_on (le_of_lt hL)
        ((hf_t.mul hut_t).intervalIntegrable 0 L) (h1.add h2) fun x _ => ?_
      nlinarith [sq_nonneg (f t x - ut t x)]
    have hw := hweak t
    linarith
  -- Step 3: Integrate in time over [0, T]
  have hcont_ut2 : Continuous (fun t => ∫ x in (0 : ℝ)..L, (ut t x) ^ 2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hut_cont.pow 2) 0 L
  have hcont_f2 : Continuous (fun t => ∫ x in (0 : ℝ)..L, (f t x) ^ 2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hf_cont.pow 2) 0 L
  have hcont_flux : Continuous (fun t => ∫ x in (0 : ℝ)..L, |ux t x| ^ (p - 2) * ux t x * uxt t x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (((continuous_pLapFlux hp).comp hux_cont).mul huxt_cont) 0 L
  have hint_lhs1 : IntervalIntegrable (fun t => (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, (ut t x) ^ 2)
      volume 0 T := (continuous_const.mul hcont_ut2).intervalIntegrable 0 T
  have hint_lhs2 : IntervalIntegrable
      (fun t => ∫ x in (0 : ℝ)..L, |ux t x| ^ (p - 2) * ux t x * uxt t x) volume 0 T :=
    hcont_flux.intervalIntegrable 0 T
  have hint_rhs : IntervalIntegrable (fun t => (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, (f t x) ^ 2)
      volume 0 T := (continuous_const.mul hcont_f2).intervalIntegrable 0 T
  have hint_ineq := intervalIntegral.integral_mono_on hT (hint_lhs1.add hint_lhs2) hint_rhs
    (fun t _ => hpoint t)
  rw [intervalIntegral.integral_add hint_lhs1 hint_lhs2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hJ_deriv t) hint_lhs2] at hint_ineq
  dsimp only [J] at hint_ineq
  linarith

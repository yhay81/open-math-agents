import OMAStatements.S_mo_325910
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Prod

open OMA.S_mo_325910 MeasureTheory

private lemma sinh_gt_self {u : ℝ} (hu : 0 < u) : u < Real.sinh u := by
  let f : ℝ → ℝ := fun x => Real.sinh x - x
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    (Real.continuous_sinh.sub continuous_id).continuousOn
  have hf_deriv : ∀ x ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv f x := by
    intro x hx
    rw [interior_Ici] at hx
    have hdx : HasDerivAt f (Real.cosh x - 1) x :=
      (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
    rw [hdx.deriv]
    have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
    have hsinh_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
    have hcosh_pos : 0 < Real.cosh x := Real.cosh_pos x
    have hsq_gt : 1 < Real.cosh x ^ 2 := by nlinarith
    have hcosh_gt : 1 < Real.cosh x := by nlinarith
    linarith
  have hmono : StrictMonoOn f (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hf_cont hf_deriv
  have h0u := hmono (le_refl (0 : ℝ)) (le_of_lt hu) hu
  simp only [f, Real.sinh_zero, sub_zero] at h0u
  linarith

private lemma sinh_lt_mul_cosh {u : ℝ} (hu : 0 < u) : Real.sinh u < u * Real.cosh u := by
  let g : ℝ → ℝ := fun x => x * Real.cosh x - Real.sinh x
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
  have hg_deriv : ∀ x ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv g x := by
    intro x hx
    rw [interior_Ici] at hx
    have hdx : HasDerivAt g (1 * Real.cosh x + x * Real.sinh x - Real.cosh x) x :=
      ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
    rw [hdx.deriv]
    have hsinh_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
    have hxpos : 0 < x := hx
    nlinarith
  have hmono : StrictMonoOn g (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hg_cont hg_deriv
  have h0u := hmono (le_refl (0 : ℝ)) (le_of_lt hu) hu
  simp only [g, zero_mul, Real.sinh_zero, sub_zero] at h0u
  linarith

private lemma sinh_div_strictMono {a₁ a₂ t : ℝ} (ha₁ : 0 < a₁) (ha : a₁ < a₂) (ht : 0 < t) :
    Real.sinh (a₁ * t) / a₁ < Real.sinh (a₂ * t) / a₂ := by
  let h : ℝ → ℝ := fun a => Real.sinh (a * t) / a
  have hh_cont : ContinuousOn h (Set.Ioi 0) := by
    refine ContinuousOn.div ?_ continuousOn_id (fun x hx => ne_of_gt hx)
    exact (Real.continuous_sinh.comp (continuous_id.mul continuous_const)).continuousOn
  have hh_deriv : ∀ x ∈ interior (Set.Ioi (0 : ℝ)), 0 < deriv h x := by
    intro x hx
    rw [interior_Ioi] at hx
    have h1 : HasDerivAt (fun a => a * t) (1 * t) x := (hasDerivAt_id x).mul_const t
    have h2 : HasDerivAt (fun a => Real.sinh (a * t)) (Real.cosh (x * t) * (1 * t)) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sinh (x * t)).comp x h1
    have h3 : HasDerivAt h ((Real.cosh (x * t) * (1 * t) * x - Real.sinh (x * t) * 1) / x ^ 2) x :=
      h2.div (hasDerivAt_id x) (ne_of_gt hx)
    rw [h3.deriv]
    have hxt : 0 < x * t := mul_pos hx ht
    have hnum : 0 < Real.cosh (x * t) * (1 * t) * x - Real.sinh (x * t) * 1 := by
      have := sinh_lt_mul_cosh hxt
      linarith
    exact div_pos hnum (sq_pos_of_pos hx)
  have hmono : StrictMonoOn h (Set.Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0) hh_cont hh_deriv
  exact hmono ha₁ (lt_trans ha₁ ha) ha

private lemma modelDensity_strictAnti {K₁ K₂ t : ℝ} (hK : K₁ < K₂) (hK₂ : K₂ ≤ 0) (ht : 0 < t) :
    modelDensity K₂ t < modelDensity K₁ t := by
  have hK₁_neg : K₁ < 0 := lt_of_lt_of_le hK hK₂
  have hK₁_ne : K₁ ≠ 0 := ne_of_lt hK₁_neg
  have ha₁ : 0 < Real.sqrt (-K₁) := Real.sqrt_pos.mpr (by linarith)
  by_cases hK₂0 : K₂ = 0
  · subst hK₂0
    simp only [modelDensity, ↓reduceIte, hK₁_ne]
    rw [lt_div_iff₀ ha₁]
    have := sinh_gt_self (mul_pos ha₁ ht)
    linarith
  · have hK₂_neg : K₂ < 0 := lt_of_le_of_ne hK₂ hK₂0
    have ha₂ : 0 < Real.sqrt (-K₂) := Real.sqrt_pos.mpr (by linarith)
    have ha_lt : Real.sqrt (-K₂) < Real.sqrt (-K₁) :=
      Real.sqrt_lt_sqrt (by linarith) (by linarith)
    simp only [modelDensity, hK₁_ne, hK₂0, ↓reduceIte]
    exact sinh_div_strictMono ha₂ ha_lt ht

private lemma modelDensity_nonneg {K t : ℝ} (ht : 0 ≤ t) : 0 ≤ modelDensity K t := by
  unfold modelDensity
  split_ifs with hK
  · exact ht
  · exact div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg (Real.sqrt_nonneg _) ht))
      (Real.sqrt_nonneg _)

private lemma modelDensity_continuous (K : ℝ) : Continuous (modelDensity K) := by
  unfold modelDensity
  split_ifs with hK
  · exact continuous_id
  · exact (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).div_const _

private lemma dirVol_strictAnti {n : ℕ} {K₁ K₂ r : ℝ}
    (hn : 2 ≤ n) (hK : K₁ < K₂) (hK₂ : K₂ ≤ 0) (hr : 0 < r) :
    dirVol n K₂ r < dirVol n K₁ r := by
  unfold dirVol
  have hcont₁ : ContinuousOn (fun t => (modelDensity K₁ t) ^ (n - 1)) (Set.Icc 0 r) :=
    ((modelDensity_continuous K₁).pow (n - 1)).continuousOn
  have hcont₂ : ContinuousOn (fun t => (modelDensity K₂ t) ^ (n - 1)) (Set.Icc 0 r) :=
    ((modelDensity_continuous K₂).pow (n - 1)).continuousOn
  have hle : ∀ t ∈ Set.Ioc 0 r, (modelDensity K₂ t) ^ (n - 1) ≤ (modelDensity K₁ t) ^ (n - 1) := by
    intro t ht
    exact le_of_lt (pow_lt_pow_left₀ (modelDensity_strictAnti hK hK₂ ht.1)
      (modelDensity_nonneg (le_of_lt ht.1)) (by omega))
  have hex : ∃ t ∈ Set.Icc 0 r, (modelDensity K₂ t) ^ (n - 1) < (modelDensity K₁ t) ^ (n - 1) := by
    refine ⟨r, ⟨le_of_lt hr, le_rfl⟩, ?_⟩
    exact pow_lt_pow_left₀ (modelDensity_strictAnti hK hK₂ hr)
      (modelDensity_nonneg (le_of_lt hr)) (by omega)
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hr hcont₂ hcont₁ hle hex

theorem OMA.solution : type_of% @OMA.S_mo_325910.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K₁ K₂ t hK hK₂ ht
    exact modelDensity_strictAnti hK hK₂ ht
  · intro n K₁ K₂ r hn hK hK₂ hr
    exact dirVol_strictAnti hn hK hK₂ hr
  · intro S _ μ _ n K_min r K hn hr hK hInt hpos
    have hconst_int : Integrable (fun _ : S => dirVol n K_min r) μ := integrable_const _
    have hdiff_int : Integrable (fun u : S => dirVol n K_min r - dirVol n (K u) r) μ :=
      hconst_int.sub hInt
    have hdiff_nonneg : ∀ u : S, 0 ≤ dirVol n K_min r - dirVol n (K u) r := by
      intro u
      rcases lt_or_eq_of_le (hK u).1 with hlt | heq
      · exact le_of_lt (sub_pos.mpr (dirVol_strictAnti hn hlt (hK u).2 hr))
      · rw [heq, sub_self]
    have hsupp : {u : S | K_min < K u} ⊆ Function.support (fun u : S => dirVol n K_min r - dirVol n (K u) r) := by
      intro u hu
      exact ne_of_gt (sub_pos.mpr (dirVol_strictAnti hn hu (hK u).2 hr))
    have hsupp_pos : 0 < μ (Function.support (fun u : S => dirVol n K_min r - dirVol n (K u) r)) :=
      lt_of_lt_of_le hpos (measure_mono hsupp)
    have hint_pos : 0 < ∫ u, (dirVol n K_min r - dirVol n (K u) r) ∂μ :=
      (integral_pos_iff_support_of_nonneg hdiff_nonneg hdiff_int).mpr hsupp_pos
    rw [integral_sub hconst_int hInt] at hint_pos
    have hconst_val : ∫ _ : S, dirVol n K_min r ∂μ = (μ Set.univ).toReal * dirVol n K_min r := by
      simp [MeasureTheory.integral_const, smul_eq_mul, Measure.real]
    linarith
  · intro X₁ X₂ _ _ _ _ μ₁ μ₂ _ _ p₁ p₂ r
    have hsub : {x : X₁ × X₂ | Real.sqrt (dist x.1 p₁ ^ 2 + dist x.2 p₂ ^ 2) < r} ⊆
        Metric.ball p₁ r ×ˢ Metric.ball p₂ r := by
      intro x hx
      change Real.sqrt (dist x.1 p₁ ^ 2 + dist x.2 p₂ ^ 2) < r at hx
      have hd1 : 0 ≤ dist x.1 p₁ := dist_nonneg
      have hd2 : 0 ≤ dist x.2 p₂ := dist_nonneg
      have h1 : dist x.1 p₁ ≤ Real.sqrt (dist x.1 p₁ ^ 2 + dist x.2 p₂ ^ 2) := by
        calc
          dist x.1 p₁ = Real.sqrt (dist x.1 p₁ ^ 2) := (Real.sqrt_sq hd1).symm
          _ ≤ Real.sqrt (dist x.1 p₁ ^ 2 + dist x.2 p₂ ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
      have h2 : dist x.2 p₂ ≤ Real.sqrt (dist x.1 p₁ ^ 2 + dist x.2 p₂ ^ 2) := by
        calc
          dist x.2 p₂ = Real.sqrt (dist x.2 p₂ ^ 2) := (Real.sqrt_sq hd2).symm
          _ ≤ Real.sqrt (dist x.1 p₁ ^ 2 + dist x.2 p₂ ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
      exact ⟨lt_of_le_of_lt h1 hx, lt_of_le_of_lt h2 hx⟩
    refine ⟨hsub, ?_⟩
    calc
      (μ₁.prod μ₂) {x : X₁ × X₂ | Real.sqrt (dist x.1 p₁ ^ 2 + dist x.2 p₂ ^ 2) < r}
        ≤ (μ₁.prod μ₂) (Metric.ball p₁ r ×ˢ Metric.ball p₂ r) := measure_mono hsub
      _ = μ₁ (Metric.ball p₁ r) * μ₂ (Metric.ball p₂ r) := Measure.prod_prod _ _

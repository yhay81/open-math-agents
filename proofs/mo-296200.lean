import OMAStatements.S_mo_296200
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.ExponentialBounds

-- Problem: Smooth curvature ≤ -1 approximation of hyperbolic cone metrics (MathOverflow 296200)
-- Credit: @yhay81

namespace OMA.P296200

private lemma self_le_sinh {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Real.sinh s - s) (Real.cosh t - 1) t := fun t =>
    (Real.hasDerivAt_sinh t).sub (hasDerivAt_id' t)
  have hmono : MonotoneOn (fun t : ℝ => Real.sinh t - t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sinh.sub continuous_id).continuousOn
    · intro t _
      exact (hd t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hd t).deriv]
      linarith [Real.one_le_cosh t]
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
  have hle := hmono h0 hx hx
  simp only [Real.sinh_zero, sub_zero] at hle
  linarith

private lemma cosh_lt_three_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : Real.cosh x < 3 := by
  rw [Real.cosh_eq]
  have h1 : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr hx1
  have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h3 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  linarith

private lemma hasDerivAt_max_cube (A ε r : ℝ) :
    HasDerivAt (fun t : ℝ => A * (max (ε - t) 0) ^ 3)
      (-3 * A * (max (ε - r) 0) ^ 2) r := by
  rcases lt_trichotomy r ε with hlt | rfl | hgt
  · have hev : (fun t : ℝ => A * (max (ε - t) 0) ^ 3) =ᶠ[nhds r]
        (fun t : ℝ => A * (ε - t) ^ 3) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      rw [Set.mem_Iio] at ht
      rw [max_eq_left (by linarith : 0 ≤ ε - t)]
    have hd : HasDerivAt (fun t : ℝ => A * (ε - t) ^ 3) (-3 * A * (ε - r) ^ 2) r := by
      have h1 : HasDerivAt (fun t : ℝ => ε - t) (-1) r := by
        simpa only [zero_sub] using (hasDerivAt_const r ε).fun_sub (hasDerivAt_id' r)
      have h2 := (h1.fun_pow 3).const_mul A
      have hval : A * ((3 : ℕ) * (ε - r) ^ (3 - 1) * -1) = -3 * A * (ε - r) ^ 2 := by
        norm_num; ring
      simpa only [hval] using h2
    rw [max_eq_left (by linarith : 0 ≤ ε - r)]
    exact hd.congr_of_eventuallyEq hev
  · simp only [sub_self, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Filter.Tendsto (fun t : ℝ => |A| * t ^ 2)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      have hc : ContinuousAt (fun t : ℝ => |A| * t ^ 2) 0 :=
        (continuous_const.mul (continuous_pow 2)).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (a := fun t : ℝ => |A| * t ^ 2) ?_ hlim
    intro t
    simp only [sub_self, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs]
    have hsub : r - (r + t) = -t := by ring
    rw [hsub]
    by_cases ht : 0 ≤ -t
    · rw [max_eq_left ht, abs_pow, abs_neg]
      by_cases ht0 : t = 0
      · simp [ht0]
      · have hpos : 0 < |t| := abs_pos.mpr ht0
        have : |t|⁻¹ * (|A| * |t| ^ 3) = |A| * t ^ 2 := by
          rw [← sq_abs t]
          field_simp [hpos.ne']
        exact le_of_eq this
    · rw [max_eq_right (le_of_not_ge ht)]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, abs_zero]
      positivity
  · have hev : (fun t : ℝ => A * (max (ε - t) 0) ^ 3) =ᶠ[nhds r] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      rw [Set.mem_Ioi] at ht
      rw [max_eq_right (by linarith : ε - t ≤ 0)]
      simp
    rw [max_eq_right (by linarith : ε - r ≤ 0)]
    simpa using (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_max_sq (A ε r : ℝ) :
    HasDerivAt (fun t : ℝ => -3 * A * (max (ε - t) 0) ^ 2)
      (6 * A * max (ε - r) 0) r := by
  rcases lt_trichotomy r ε with hlt | rfl | hgt
  · have hev : (fun t : ℝ => -3 * A * (max (ε - t) 0) ^ 2) =ᶠ[nhds r]
        (fun t : ℝ => -3 * A * (ε - t) ^ 2) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      rw [Set.mem_Iio] at ht
      rw [max_eq_left (by linarith : 0 ≤ ε - t)]
    have hd : HasDerivAt (fun t : ℝ => -3 * A * (ε - t) ^ 2) (6 * A * (ε - r)) r := by
      have h1 : HasDerivAt (fun t : ℝ => ε - t) (-1) r := by
        simpa only [zero_sub] using (hasDerivAt_const r ε).fun_sub (hasDerivAt_id' r)
      have h2 := (h1.fun_pow 2).const_mul (-3 * A)
      have hval : -3 * A * ((2 : ℕ) * (ε - r) ^ (2 - 1) * -1) = 6 * A * (ε - r) := by
        norm_num; ring
      simpa only [hval] using h2
    rw [max_eq_left (by linarith : 0 ≤ ε - r)]
    exact hd.congr_of_eventuallyEq hev
  · simp only [sub_self, max_self, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Filter.Tendsto (fun t : ℝ => 3 * |A| * |t|)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      have hc : ContinuousAt (fun t : ℝ => 3 * |A| * |t|) 0 :=
        (continuous_const.mul continuous_abs).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (a := fun t : ℝ => 3 * |A| * |t|) ?_ hlim
    intro t
    simp only [sub_self, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs]
    have hsub : r - (r + t) = -t := by ring
    rw [hsub]
    by_cases ht : 0 ≤ -t
    · rw [max_eq_left ht, abs_pow, abs_neg]
      by_cases ht0 : t = 0
      · simp [ht0]
      · have hpos : 0 < |t| := abs_pos.mpr ht0
        have h3 : (|3| : ℝ) = 3 := by norm_num
        rw [h3, abs_neg]
        exact le_of_eq (by field_simp [hpos.ne'])
    · rw [max_eq_right (le_of_not_ge ht)]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, abs_zero]
      positivity
  · have hev : (fun t : ℝ => -3 * A * (max (ε - t) 0) ^ 2) =ᶠ[nhds r]
        (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      rw [Set.mem_Ioi] at ht
      rw [max_eq_right (by linarith : ε - t ≤ 0)]
      simp
    rw [max_eq_right (by linarith : ε - r ≤ 0)]
    simpa using (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev

private lemma part1 (a ε : ℝ) (ha : 1 < a) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (c : ℝ) (f f' f'' : ℝ → ℝ),
      0 < c ∧ c < ε ∧
      (∀ r : ℝ, HasDerivAt f (f' r) r) ∧
      (∀ r : ℝ, HasDerivAt f' (f'' r) r) ∧
      Continuous f'' ∧
      f 0 = 0 ∧ f' 0 = 1 ∧
      (∀ r : ℝ, ε ≤ r → f r = a * Real.sinh (r - c)) ∧
      (∀ r : ℝ, 0 < r → 0 < f r ∧ -f'' r / f r ≤ -1) := by
  let h : ℝ → ℝ := fun c => a * Real.cosh c - 3 * a * Real.sinh c / ε
  have hh_cont : ContinuousOn h (Set.Icc 0 ε) := by
    refine Continuous.continuousOn ?_
    exact (continuous_const.mul Real.continuous_cosh).sub
      ((continuous_const.mul Real.continuous_sinh).div_const ε)
  have hh0 : 1 < h 0 := by
    simp only [h, Real.cosh_zero, mul_one, Real.sinh_zero, mul_zero, zero_div, sub_zero]
    exact ha
  have hhε : h ε < 1 := by
    have hsinh : ε ≤ Real.sinh ε := self_le_sinh (le_of_lt hε0)
    have hcosh : Real.cosh ε < 3 := cosh_lt_three_of_le_one (le_of_lt hε0) hε1
    have hdiv : 1 ≤ Real.sinh ε / ε := (one_le_div hε0).mpr hsinh
    have h1 : 3 * a ≤ 3 * a * Real.sinh ε / ε := by
      rw [mul_div_assoc]
      nlinarith
    have h2 : a * Real.cosh ε < 3 * a := by nlinarith
    simp only [h]
    linarith
  have hmem : (1 : ℝ) ∈ Set.Icc (h ε) (h 0) := ⟨le_of_lt hhε, le_of_lt hh0⟩
  rcases intermediate_value_Icc' (le_of_lt hε0) hh_cont hmem with ⟨c, ⟨hc0, hcε⟩, hhc⟩
  have hc0_pos : 0 < c := by
    refine lt_of_le_of_ne hc0 ?_
    rintro rfl
    linarith
  have hcε_lt : c < ε := by
    refine lt_of_le_of_ne hcε ?_
    rintro rfl
    linarith
  let A : ℝ := a * Real.sinh c / ε ^ 3
  have hA_pos : 0 < A := by
    have hsc : 0 < Real.sinh c := Real.sinh_pos_iff.mpr hc0_pos
    positivity
  let f : ℝ → ℝ := fun r => a * Real.sinh (r - c) + A * (max (ε - r) 0) ^ 3
  let f' : ℝ → ℝ := fun r => a * Real.cosh (r - c) + -3 * A * (max (ε - r) 0) ^ 2
  let f'' : ℝ → ℝ := fun r => a * Real.sinh (r - c) + 6 * A * max (ε - r) 0
  have hf' : ∀ r, HasDerivAt f (f' r) r := by
    intro r
    have hs : HasDerivAt (fun t : ℝ => t - c) 1 r := by
      simpa only [sub_zero] using (hasDerivAt_id' r).fun_sub (hasDerivAt_const r c)
    have h1 : HasDerivAt (fun t : ℝ => a * Real.sinh (t - c)) (a * Real.cosh (r - c)) r := by
      simpa only [Function.comp_def, mul_one] using ((Real.hasDerivAt_sinh (r - c)).comp r hs).const_mul a
    exact h1.add (hasDerivAt_max_cube A ε r)
  have hf'' : ∀ r, HasDerivAt f' (f'' r) r := by
    intro r
    have hs : HasDerivAt (fun t : ℝ => t - c) 1 r := by
      simpa only [sub_zero] using (hasDerivAt_id' r).fun_sub (hasDerivAt_const r c)
    have h1 : HasDerivAt (fun t : ℝ => a * Real.cosh (t - c)) (a * Real.sinh (r - c)) r := by
      simpa only [Function.comp_def, mul_one] using ((Real.hasDerivAt_cosh (r - c)).comp r hs).const_mul a
    exact h1.add (hasDerivAt_max_sq A ε r)
  have hf''_cont : Continuous f'' := by
    exact (continuous_const.mul (Real.continuous_sinh.comp (continuous_id.sub continuous_const))).add
      (continuous_const.mul ((continuous_const.sub continuous_id).max continuous_const))
  have hf0 : f 0 = 0 := by
    simp only [f, zero_sub, Real.sinh_neg, sub_zero, max_eq_left (le_of_lt hε0), A]
    field_simp [hε0.ne']
    ring
  have hf'0 : f' 0 = 1 := by
    have hhc' : a * Real.cosh c - 3 * a * Real.sinh c / ε = 1 := hhc
    simp only [f', zero_sub, Real.cosh_neg, sub_zero, max_eq_left (le_of_lt hε0), A]
    have hεne : ε ≠ 0 := hε0.ne'
    have : a * Real.cosh c + -3 * (a * Real.sinh c / ε ^ 3) * ε ^ 2 =
        a * Real.cosh c - 3 * a * Real.sinh c / ε := by
      field_simp [hεne]
      ring
    linarith
  have hf_ge : ∀ r : ℝ, ε ≤ r → f r = a * Real.sinh (r - c) := by
    intro r hr
    simp only [f, max_eq_right (by linarith : ε - r ≤ 0), ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero]
  have hdiff_nonneg : ∀ r : ℝ, 0 ≤ r → f r ≤ f'' r := by
    intro r hr
    let u := max (ε - r) 0
    have hu0 : 0 ≤ u := le_max_right _ _
    have hu1 : u ≤ 1 := max_le (by linarith) (by norm_num)
    have hcalc : f'' r - f r = A * u * (6 - u ^ 2) := by
      simp only [f, f'', u]
      ring
    have hpos : 0 ≤ A * u * (6 - u ^ 2) := by
      have : u ^ 2 ≤ 1 := by nlinarith
      have : 0 ≤ 6 - u ^ 2 := by linarith
      positivity
    linarith
  have hf_pos : ∀ r : ℝ, 0 < r → 0 < f r := by
    let g : ℝ → ℝ := fun r => f' r * Real.cosh r - f r * Real.sinh r
    have hg_deriv : ∀ r, HasDerivAt g ((f'' r - f r) * Real.cosh r) r := by
      intro r
      have h1 := (hf'' r).fun_mul (Real.hasDerivAt_cosh r)
      have h2 := (hf' r).fun_mul (Real.hasDerivAt_sinh r)
      have hval : (f'' r * Real.cosh r + f' r * Real.sinh r) -
          (f' r * Real.sinh r + f r * Real.cosh r) = (f'' r - f r) * Real.cosh r := by ring
      simpa only [hval] using h1.fun_sub h2
    have hg_mono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact Continuous.continuousOn
          (((continuous_iff_continuousAt.mpr (fun r => (hf'' r).continuousAt)).mul Real.continuous_cosh).sub
            ((continuous_iff_continuousAt.mpr (fun r => (hf' r).continuousAt)).mul Real.continuous_sinh))
      · intro r _
        exact (hg_deriv r).differentiableAt.differentiableWithinAt
      · intro r hr
        rw [(hg_deriv r).deriv]
        have hr0 : 0 ≤ r := le_of_lt (by simpa [interior_Ici] using hr)
        have h1 : 0 ≤ f'' r - f r := sub_nonneg.mpr (hdiff_nonneg r hr0)
        have h2 : 0 < Real.cosh r := Real.cosh_pos r
        positivity
    have hg_pos : ∀ r : ℝ, 0 ≤ r → 0 < g r := by
      intro r hr
      have hle := hg_mono (Set.mem_Ici.mpr le_rfl) hr hr
      have hg0 : g 0 = 1 := by simp [g, hf0, hf'0]
      linarith
    let q : ℝ → ℝ := fun r => f r / Real.cosh r
    have hq_deriv : ∀ r, HasDerivAt q (g r / (Real.cosh r) ^ 2) r := by
      intro r
      exact (hf' r).div (Real.hasDerivAt_cosh r) (Real.cosh_pos r).ne'
    have hq_mono : StrictMonoOn q (Set.Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      · exact Continuous.continuousOn
          (((continuous_iff_continuousAt.mpr (fun r => (hf' r).continuousAt)).div
            Real.continuous_cosh (fun r => (Real.cosh_pos r).ne')))
      · intro r hr
        rw [(hq_deriv r).deriv]
        have hr0 : 0 ≤ r := le_of_lt (by simpa [interior_Ici] using hr)
        exact div_pos (hg_pos r hr0) (sq_pos_of_pos (Real.cosh_pos r))
    intro r hr
    have hlt := hq_mono (Set.mem_Ici.mpr le_rfl) (le_of_lt hr) hr
    have hq0 : q 0 = 0 := by simp [q, hf0]
    rw [hq0] at hlt
    exact (div_pos_iff_of_pos_right (Real.cosh_pos r)).mp hlt
  refine ⟨c, f, f', f'', hc0_pos, hcε_lt, hf', hf'', hf''_cont, hf0, hf'0, hf_ge, ?_⟩
  intro r hr
  have hfp := hf_pos r hr
  refine ⟨hfp, ?_⟩
  rw [div_le_iff₀ hfp]
  linarith [hdiff_nonneg r (le_of_lt hr)]

private lemma part2 (a ε : ℝ) (ha : 1 < a) (hε0 : 0 < ε)
    (f f' f'' : ℝ → ℝ)
    (hf' : ∀ r : ℝ, HasDerivAt f (f' r) r)
    (hf'' : ∀ r : ℝ, HasDerivAt f' (f'' r) r)
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 1)
    (hf_ge : ∀ r : ℝ, ε ≤ r → f r = a * Real.sinh r) :
    ¬ (∀ r ∈ Set.Ioo 0 ε, f r ≤ f'' r) := by
  intro hcurv
  have hfε : f ε = a * Real.sinh ε := hf_ge ε le_rfl
  have hf'ε : f' ε = a * Real.cosh ε := by
    have h1 : HasDerivWithinAt f (f' ε) (Set.Ici ε) ε := (hf' ε).hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun r : ℝ => a * Real.sinh r) (a * Real.cosh ε) (Set.Ici ε) ε :=
      ((Real.hasDerivAt_sinh ε).const_mul a).hasDerivWithinAt
    have h2' : HasDerivWithinAt f (a * Real.cosh ε) (Set.Ici ε) ε :=
      h2.congr (fun r hr => hf_ge r hr) hfε
    have hu : UniqueDiffWithinAt ℝ (Set.Ici ε) ε := uniqueDiffOn_Ici ε ε (Set.mem_Ici.mpr le_rfl)
    rw [← h1.derivWithin hu, h2'.derivWithin hu]
  let W : ℝ → ℝ := fun r => f' r * Real.sinh r - f r * Real.cosh r
  have hW_deriv : ∀ r, HasDerivAt W ((f'' r - f r) * Real.sinh r) r := by
    intro r
    have h1 := (hf'' r).fun_mul (Real.hasDerivAt_sinh r)
    have h2 := (hf' r).fun_mul (Real.hasDerivAt_cosh r)
    have hval : (f'' r * Real.sinh r + f' r * Real.cosh r) -
        (f' r * Real.cosh r + f r * Real.sinh r) = (f'' r - f r) * Real.sinh r := by ring
    simpa only [hval] using h1.fun_sub h2
  have hW_mono : MonotoneOn W (Set.Icc 0 ε) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 ε)
    · exact Continuous.continuousOn
        (((continuous_iff_continuousAt.mpr (fun r => (hf'' r).continuousAt)).mul Real.continuous_sinh).sub
          ((continuous_iff_continuousAt.mpr (fun r => (hf' r).continuousAt)).mul Real.continuous_cosh))
    · intro r _
      exact (hW_deriv r).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [(hW_deriv r).deriv]
      have hroo : r ∈ Set.Ioo 0 ε := by simpa [interior_Icc] using hr
      have h1 : 0 ≤ f'' r - f r := sub_nonneg.mpr (hcurv r hroo)
      have h2 : 0 ≤ Real.sinh r := le_of_lt (Real.sinh_pos_iff.mpr hroo.1)
      positivity
  have hW0 : W 0 = 0 := by simp [W, hf0]
  have hWε : W ε = 0 := by simp [W, hfε, hf'ε]; ring
  have hW_zero : ∀ r ∈ Set.Icc 0 ε, W r = 0 := by
    intro r hr
    have h1 := hW_mono ⟨le_rfl, le_of_lt hε0⟩ hr hr.1
    have h2 := hW_mono hr ⟨le_of_lt hε0, le_rfl⟩ hr.2
    linarith
  let q : ℝ → ℝ := fun r => f r / Real.sinh r
  have hq_deriv : ∀ r ∈ Set.Ioo 0 ε, HasDerivAt q 0 r := by
    intro r hr
    have hsh : Real.sinh r ≠ 0 := (Real.sinh_pos_iff.mpr hr.1).ne'
    have hd : HasDerivAt q ((f' r * Real.sinh r - f r * Real.cosh r) / Real.sinh r ^ 2) r :=
      (hf' r).div (Real.hasDerivAt_sinh r) hsh
    have hw : f' r * Real.sinh r - f r * Real.cosh r = 0 :=
      hW_zero r ⟨le_of_lt hr.1, le_of_lt hr.2⟩
    simpa only [hw, zero_div] using hd
  have hq_const : ∀ r ∈ Set.Ioc 0 ε, q r = a := by
    have hq_cont : ContinuousOn q (Set.Ioc 0 ε) := by
      intro r hr
      exact ((hf' r).continuousAt.div Real.continuous_sinh.continuousAt
        (Real.sinh_pos_iff.mpr hr.1).ne').continuousWithinAt
    have hq_diff : DifferentiableOn ℝ q (interior (Set.Ioc 0 ε)) := by
      intro r hr
      have hroo : r ∈ Set.Ioo 0 ε := by simpa [interior_Ioc] using hr
      exact (hq_deriv r hroo).differentiableAt.differentiableWithinAt
    have hq_mono : MonotoneOn q (Set.Ioc 0 ε) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 ε) hq_cont hq_diff
      intro r hr
      have hroo : r ∈ Set.Ioo 0 ε := by simpa [interior_Ioc] using hr
      rw [(hq_deriv r hroo).deriv]
    have hq_anti : AntitoneOn q (Set.Ioc 0 ε) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 ε) hq_cont hq_diff
      intro r hr
      have hroo : r ∈ Set.Ioo 0 ε := by simpa [interior_Ioc] using hr
      rw [(hq_deriv r hroo).deriv]
    intro r hr
    have h1 := hq_mono hr ⟨hε0, le_rfl⟩ hr.2
    have h2 := hq_anti hr ⟨hε0, le_rfl⟩ hr.2
    have hqε : q ε = a := by
      simp only [q, hfε]
      field_simp [(Real.sinh_pos_iff.mpr hε0).ne']
    linarith
  have hf_eq : ∀ r ∈ Set.Icc 0 ε, f r = a * Real.sinh r := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hrpos
    · simp [hf0]
    · have := hq_const r ⟨hrpos, hr.2⟩
      simp only [q] at this
      have hsh : Real.sinh r ≠ 0 := (Real.sinh_pos_iff.mpr hrpos).ne'
      calc f r = (f r / Real.sinh r) * Real.sinh r := (div_mul_cancel₀ _ hsh).symm
        _ = a * Real.sinh r := by rw [this]
  have h1 : HasDerivWithinAt f (f' 0) (Set.Icc 0 ε) 0 := (hf' 0).hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun r : ℝ => a * Real.sinh r) (a * Real.cosh 0) (Set.Icc 0 ε) 0 :=
    ((Real.hasDerivAt_sinh 0).const_mul a).hasDerivWithinAt
  have h2' : HasDerivWithinAt f (a * Real.cosh 0) (Set.Icc 0 ε) 0 :=
    h2.congr hf_eq (by simp [hf0])
  have heq : f' 0 = a * Real.cosh 0 := by
    have hu : UniqueDiffWithinAt ℝ (Set.Icc 0 ε) 0 :=
      uniqueDiffOn_Icc hε0 0 ⟨le_rfl, le_of_lt hε0⟩
    rw [← h1.derivWithin hu, h2'.derivWithin hu]
  simp only [Real.cosh_zero, mul_one, hf'0] at heq
  linarith

end OMA.P296200

open OMA.S_mo_296200 OMA.P296200 in
theorem OMA.solution : type_of% @OMA.S_mo_296200.main :=
  ⟨part1, part2⟩

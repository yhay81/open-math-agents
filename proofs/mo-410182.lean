import OMAStatements.S_mo_410182
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_410182.main := by
  have hpi : (∫ x in (-1 : ℝ)..1, (2 : ℝ) / (1 + x ^ 2)) = Real.pi := by
    have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ 2 * Real.arctan t) (2 / (1 + x ^ 2)) x := by
      intro x _
      exact ((Real.hasDerivAt_arctan x).const_mul (2 : ℝ)).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun x : ℝ ↦ (2 : ℝ) / (1 + x ^ 2)) MeasureTheory.volume (-1) 1 := by
      apply Continuous.intervalIntegrable
      apply continuous_const.div (continuous_const.add (continuous_pow 2))
      intro x; exact (by positivity : (0 : ℝ) < 1 + x ^ 2).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    rw [Real.arctan_neg, Real.arctan_one]
    ring
  have hlog2 : (∫ x in (0 : ℝ)..1, (1 : ℝ) / (1 + x)) = Real.log 2 := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
      intro x hx
      have hpos : 0 < 1 + x := by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
        linarith [hx.1]
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add 1
      exact ((Real.hasDerivAt_log hpos.ne').comp x h1).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun x : ℝ ↦ (1 : ℝ) / (1 + x)) MeasureTheory.volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      apply ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
      intro x hx; change (1 : ℝ) + x ≠ 0; linarith [hx.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num
  have hlogn : ∀ n : ℕ, 1 ≤ n → (∫ x in (1 : ℝ)..(n : ℝ), (1 : ℝ) / x) = Real.log (n : ℝ) := by
    intro n hn
    have hne : (n : ℝ) ≥ 1 := by exact_mod_cast hn
    have hderiv : ∀ x ∈ Set.uIcc (1 : ℝ) (n : ℝ), HasDerivAt Real.log (1 / x) x := by
      intro x hx
      rw [Set.uIcc_of_le hne] at hx
      have hpos : 0 < x := by linarith [hx.1]
      simpa [one_div] using Real.hasDerivAt_log hpos.ne'
    have hint : IntervalIntegrable (fun x : ℝ ↦ (1 : ℝ) / x) MeasureTheory.volume 1 (n : ℝ) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hne]
      apply ContinuousOn.div continuousOn_const continuousOn_id
      intro x hx; change x ≠ 0; linarith [hx.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.log_one, sub_zero]
  refine ⟨hpi, hlog2, hlogn, ?_, ?_, ?_⟩
  · intro m n hm hn
    rw [hlogn m hm, hlogn n hn, hlogn (m * n) (Nat.mul_pos hm hn)]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_mul, Real.log_mul hm0 hn0]
  · rw [hlog2]; exact Real.log_pos (by norm_num)
  · rw [hpi]; exact Real.pi_pos

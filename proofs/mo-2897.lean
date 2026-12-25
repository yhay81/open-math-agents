import OMAStatements.S_mo_2897
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_2897.main := by
  let c : ℝ := Real.sqrt (1 / 2)
  let s : ℝ := Real.sqrt ((1 + 1 / Real.sqrt 3) / 2)
  let t : ℝ := Real.sqrt ((1 - 1 / Real.sqrt 3) / 2)
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1s : 0 ≤ (1 + 1 / Real.sqrt 3) / 2 := by positivity
  have h1t : 0 ≤ (1 - 1 / Real.sqrt 3) / 2 := by
    have : 1 / Real.sqrt 3 ≤ 1 := by
      rw [div_le_one h3pos]
      nlinarith
    linarith
  have hs2 : s ^ 2 = (1 + 1 / Real.sqrt 3) / 2 := Real.sq_sqrt h1s
  have ht2 : t ^ 2 = (1 - 1 / Real.sqrt 3) / 2 := Real.sq_sqrt h1t
  have hst : s * t = Real.sqrt (1 / 6) := by
    have : s ^ 2 * t ^ 2 = 1 / 6 := by
      rw [hs2, ht2]
      field_simp [h3pos.ne']
      nlinarith [h3sq]
    have hnn : 0 ≤ s * t := by positivity
    rw [← Real.sqrt_sq hnn, mul_pow, this]
  have hst2 : (s * t) ^ 2 = 1 / 6 := by
    rw [mul_pow, hs2, ht2]
    field_simp [h3pos.ne']
    nlinarith [h3sq]
  let a : ℂ := (s : ℂ)
  let b : ℂ := (t : ℂ) * ((1 + Complex.I) / (Real.sqrt 2 : ℂ))
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  refine ⟨a, b, ?_, ?_, ?_, ?_⟩
  · simp [a, b, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    nlinarith [hs2, ht2, h2sq]
  · simp [a, b, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    nlinarith [hst2, h2sq]
  · simp [a, b, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    have hsub : s ^ 2 - t ^ 2 = 1 / Real.sqrt 3 := by linarith [hs2, ht2]
    have hsub2 : (s ^ 2 - t ^ 2) ^ 2 = 1 / 3 := by
      rw [hsub]
      field_simp [h3pos.ne']
      linarith [h3sq]
    rw [h2sq]
    nlinarith [hsub2]
  · simp [a, b, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    nlinarith [hst2, h2sq]

import OMAStatements.S_mo_359135
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_359135.main := by
  intro H _ _ A z hA hzim
  have him_pos : 0 < |z.im| := abs_pos.mpr hzim
  have hcoerc : ∀ v : H, |z.im| * ‖v‖ ≤ ‖A v - z • v‖ := by
    intro v
    have hinner : inner ℂ v (A v - z • v) = inner ℂ v (A v) - z * (‖v‖ ^ 2 : ℂ) := by
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp
    have him : (inner ℂ v (A v - z • v)).im = -z.im * ‖v‖ ^ 2 := by
      rw [hinner, Complex.sub_im, (hA v).1]
      have hmul : (z * (‖v‖ ^ 2 : ℂ)).im = z.im * ‖v‖ ^ 2 := by
        rw [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hmul]
      ring
    have habs : |z.im| * ‖v‖ ^ 2 ≤ ‖v‖ * ‖A v - z • v‖ := by
      have h1 : |z.im| * ‖v‖ ^ 2 = |(inner ℂ v (A v - z • v)).im| := by
        rw [him, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ‖v‖)]
      have h2 : |(inner ℂ v (A v - z • v)).im| ≤ ‖inner ℂ v (A v - z • v)‖ :=
        Complex.abs_im_le_norm _
      have h3 : ‖inner ℂ v (A v - z • v)‖ ≤ ‖v‖ * ‖A v - z • v‖ :=
        norm_inner_le_norm v (A v - z • v)
      linarith
    by_cases hv : ‖v‖ = 0
    · rw [hv, mul_zero]
      exact norm_nonneg _
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
      nlinarith
  refine ⟨hcoerc, ?_, ?_⟩
  · intro v
    have hinner : inner ℂ v (A v - z • v) = inner ℂ v (A v) - z * (‖v‖ ^ 2 : ℂ) := by
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp
    have hre : (inner ℂ v (A v - z • v)).re = (inner ℂ v (A v)).re - z.re * ‖v‖ ^ 2 := by
      rw [hinner, Complex.sub_re]
      have hmul : (z * (‖v‖ ^ 2 : ℂ)).re = z.re * ‖v‖ ^ 2 := by
        rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hmul]
    have h1 : (inner ℂ v (A v - z • v)).re ≤ ‖v‖ * ‖A v - z • v‖ := by
      have ha : (inner ℂ v (A v - z • v)).re ≤ |(inner ℂ v (A v - z • v)).re| := le_abs_self _
      have hb : |(inner ℂ v (A v - z • v)).re| ≤ ‖inner ℂ v (A v - z • v)‖ :=
        Complex.abs_re_le_norm _
      have hc : ‖inner ℂ v (A v - z • v)‖ ≤ ‖v‖ * ‖A v - z • v‖ :=
        norm_inner_le_norm v (A v - z • v)
      linarith
    have h2 : z.re * ‖v‖ ^ 2 ≤ |z.re| * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self z.re) (sq_nonneg _)
    have hv_le : ‖v‖ ≤ ‖A v - z • v‖ / |z.im| := by
      rw [le_div_iff₀ him_pos, mul_comm]
      exact hcoerc v
    have hv_mul : ‖v‖ * ‖A v - z • v‖ ≤ (1 / |z.im|) * ‖A v - z • v‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hv_le (norm_nonneg (A v - z • v))
      have heq : ‖A v - z • v‖ / |z.im| * ‖A v - z • v‖ = (1 / |z.im|) * ‖A v - z • v‖ ^ 2 := by
        ring
      linarith
    have hv_sq : ‖v‖ ^ 2 ≤ ‖A v - z • v‖ ^ 2 / |z.im| ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg v) hv_le 2
      rwa [div_pow] at h
    have hv_sq_mul : |z.re| * ‖v‖ ^ 2 ≤ (|z.re| / |z.im| ^ 2) * ‖A v - z • v‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hv_sq (abs_nonneg z.re)
      have heq : |z.re| * (‖A v - z • v‖ ^ 2 / |z.im| ^ 2) =
          (|z.re| / |z.im| ^ 2) * ‖A v - z • v‖ ^ 2 := by ring
      linarith
    linarith
  · intro u v huv
    have hdiff : A (u - v) - z • (u - v) = 0 := by
      rw [map_sub, smul_sub]
      have : (A u - z • u) - (A v - z • v) = 0 := sub_eq_zero.mpr huv
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    have hle := hcoerc (u - v)
    rw [hdiff, norm_zero] at hle
    have hnorm0 : ‖u - v‖ = 0 := by
      have hnn := norm_nonneg (u - v)
      nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

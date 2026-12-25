import OMAStatements.S_mo_125564
import Mathlib

open OMA.S_mo_125564 Matrix

private lemma two_cos_sub (u v : ℝ) :
    (2 : ℂ) * (Real.cos (u - v) : ℂ) =
      (Complex.exp (u * Complex.I) ^ 2 + Complex.exp (v * Complex.I) ^ 2) /
        (Complex.exp (u * Complex.I) * Complex.exp (v * Complex.I)) := by
  have ha : Complex.exp (u * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hb : Complex.exp (v * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hcos : (2 : ℂ) * (Real.cos (u - v) : ℂ) =
      Complex.exp (((u - v : ℝ) : ℂ) * Complex.I) + Complex.exp (-(((u - v : ℝ) : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_cos, Complex.cos]
    ring
  rw [hcos]
  have h1 : Complex.exp (((u - v : ℝ) : ℂ) * Complex.I) =
      Complex.exp (u * Complex.I) / Complex.exp (v * Complex.I) := by
    rw [← Complex.exp_sub]; congr 1; push_cast; ring
  have h2 : Complex.exp (-(((u - v : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (v * Complex.I) / Complex.exp (u * Complex.I) := by
    rw [← Complex.exp_sub]; congr 1; push_cast; ring
  rw [h1, h2]
  field_simp [ha, hb]

private lemma two_sin_sub (u v : ℝ) :
    (2 : ℂ) * (Real.sin (u - v) : ℂ) =
      -Complex.I * (Complex.exp (u * Complex.I) ^ 2 - Complex.exp (v * Complex.I) ^ 2) /
        (Complex.exp (u * Complex.I) * Complex.exp (v * Complex.I)) := by
  have ha : Complex.exp (u * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hb : Complex.exp (v * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hsin : (2 : ℂ) * (Real.sin (u - v) : ℂ) =
      (Complex.exp (-(((u - v : ℝ) : ℂ) * Complex.I)) - Complex.exp (((u - v : ℝ) : ℂ) * Complex.I)) *
        Complex.I := by
    rw [Complex.ofReal_sin, Complex.sin]
    ring
  rw [hsin]
  have h1 : Complex.exp (((u - v : ℝ) : ℂ) * Complex.I) =
      Complex.exp (u * Complex.I) / Complex.exp (v * Complex.I) := by
    rw [← Complex.exp_sub]; congr 1; push_cast; ring
  have h2 : Complex.exp (-(((u - v : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (v * Complex.I) / Complex.exp (u * Complex.I) := by
    rw [← Complex.exp_sub]; congr 1; push_cast; ring
  rw [h1, h2]
  field_simp [ha, hb]
  ring

private lemma cauchy2 (x0 x1 y0 y1 : ℂ)
    (h00 : x0 + y0 ≠ 0) (h01 : x0 + y1 ≠ 0) (h10 : x1 + y0 ≠ 0) (h11 : x1 + y1 ≠ 0) :
    1 / ((x0 + y0) * (x1 + y1)) - 1 / ((x0 + y1) * (x1 + y0)) =
      -((x1 - x0) * (y0 - y1)) / ((x0 + y0) * (x0 + y1) * (x1 + y0) * (x1 + y1)) := by
  field_simp [h00, h01, h10, h11]
  ring

private lemma cauchy3 (x0 x1 x2 y0 y1 y2 : ℂ)
    (h00 : x0 + y0 ≠ 0) (h01 : x0 + y1 ≠ 0) (h02 : x0 + y2 ≠ 0)
    (h10 : x1 + y0 ≠ 0) (h11 : x1 + y1 ≠ 0) (h12 : x1 + y2 ≠ 0)
    (h20 : x2 + y0 ≠ 0) (h21 : x2 + y1 ≠ 0) (h22 : x2 + y2 ≠ 0) :
    1 / (x0 + y0) * (1 / (x1 + y1) * (1 / (x2 + y2)) - 1 / (x1 + y2) * (1 / (x2 + y1))) -
    1 / (x0 + y1) * (1 / (x1 + y0) * (1 / (x2 + y2)) - 1 / (x1 + y2) * (1 / (x2 + y0))) +
    1 / (x0 + y2) * (1 / (x1 + y0) * (1 / (x2 + y1)) - 1 / (x1 + y1) * (1 / (x2 + y0))) =
      -((x1 - x0) * (x2 - x0) * (x2 - x1) * ((y0 - y1) * (y0 - y2) * (y1 - y2))) /
        ((x0 + y0) * (x0 + y1) * (x0 + y2) *
         (x1 + y0) * (x1 + y1) * (x1 + y2) *
         (x2 + y0) * (x2 + y1) * (x2 + y2)) := by
  field_simp [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_125564.main := by
  constructor
  · intro μ ν hcos
    have hsum_ne : ∀ i j : Fin 2,
        Complex.exp (μ i * Complex.I) ^ 2 + Complex.exp (ν j * Complex.I) ^ 2 ≠ 0 := by
      intro i j hz
      have h := two_cos_sub (μ i) (ν j)
      rw [hz, zero_div] at h
      have hne : (2 : ℂ) * (Real.cos (μ i - ν j) : ℂ) ≠ 0 := by
        exact_mod_cast mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (hcos i j)
      exact hne h
    have hfilt : (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p => p.1 < p.2) =
        {(0, 1)} := by decide
    rw [hfilt, Finset.prod_singleton, Finset.prod_singleton, Fintype.prod_prod_type, Fin.prod_univ_two]
    simp only [Fin.prod_univ_two, Matrix.det_fin_two, Matrix.of_apply]
    have hcast :
        ((1 / (2 * Real.cos (μ 0 - ν 0)) * (1 / (2 * Real.cos (μ 1 - ν 1))) -
          1 / (2 * Real.cos (μ 0 - ν 1)) * (1 / (2 * Real.cos (μ 1 - ν 0))) : ℝ) : ℂ) =
        ((2 * Real.sin (μ 1 - μ 0) * (2 * Real.sin (ν 0 - ν 1)) /
          (2 * Real.cos (μ 0 - ν 0) * (2 * Real.cos (μ 0 - ν 1)) *
            (2 * Real.cos (μ 1 - ν 0) * (2 * Real.cos (μ 1 - ν 1)))) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one]
      rw [two_cos_sub (μ 0) (ν 0), two_cos_sub (μ 0) (ν 1),
        two_cos_sub (μ 1) (ν 0), two_cos_sub (μ 1) (ν 1),
        two_sin_sub (μ 1) (μ 0), two_sin_sub (ν 0) (ν 1)]
      have ha0 : Complex.exp (μ 0 * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      have ha1 : Complex.exp (μ 1 * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      have hb0 : Complex.exp (ν 0 * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      have hb1 : Complex.exp (ν 1 * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      have h00 := hsum_ne 0 0
      have h01 := hsum_ne 0 1
      have h10 := hsum_ne 1 0
      have h11 := hsum_ne 1 1
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      have hflip : ∀ r : ℝ, (r : ℂ) * Complex.I = Complex.I * (r : ℂ) := fun r => mul_comm _ _
      simp_rw [hflip] at ha0 ha1 hb0 hb1 h00 h01 h10 h11 ⊢
      field_simp [ha0, ha1, hb0, hb1, h00, h01, h10, h11]
      rw [show (Complex.I ^ 2) = -1 from hI]
      ring
    exact_mod_cast hcast
  · intro μ ν hcos
    have hsum_ne : ∀ i j : Fin 3,
        Complex.exp (μ i * Complex.I) ^ 2 + Complex.exp (ν j * Complex.I) ^ 2 ≠ 0 := by
      intro i j hz
      have h := two_cos_sub (μ i) (ν j)
      rw [hz, zero_div] at h
      have hne : (2 : ℂ) * (Real.cos (μ i - ν j) : ℂ) ≠ 0 := by
        exact_mod_cast mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (hcos i j)
      exact hne h
    have hfilt : (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => p.1 < p.2) =
        {(0, 1), (0, 2), (1, 2)} := by decide
    have hprod3 : ∀ f : Fin 3 × Fin 3 → ℝ,
        ∏ p ∈ ({(0, 1), (0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)), f p =
          f (0, 1) * f (0, 2) * f (1, 2) := by
      intro f
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rw [hfilt, hprod3, hprod3, Fintype.prod_prod_type]
    simp only [Fin.prod_univ_three, Matrix.det_fin_three, Matrix.of_apply]
    have hcast :
        ((1 / (2 * Real.cos (μ 0 - ν 0)) * (1 / (2 * Real.cos (μ 1 - ν 1))) * (1 / (2 * Real.cos (μ 2 - ν 2))) -
          1 / (2 * Real.cos (μ 0 - ν 0)) * (1 / (2 * Real.cos (μ 1 - ν 2))) * (1 / (2 * Real.cos (μ 2 - ν 1))) -
          1 / (2 * Real.cos (μ 0 - ν 1)) * (1 / (2 * Real.cos (μ 1 - ν 0))) * (1 / (2 * Real.cos (μ 2 - ν 2))) +
          1 / (2 * Real.cos (μ 0 - ν 1)) * (1 / (2 * Real.cos (μ 1 - ν 2))) * (1 / (2 * Real.cos (μ 2 - ν 0))) +
          1 / (2 * Real.cos (μ 0 - ν 2)) * (1 / (2 * Real.cos (μ 1 - ν 0))) * (1 / (2 * Real.cos (μ 2 - ν 1))) -
          1 / (2 * Real.cos (μ 0 - ν 2)) * (1 / (2 * Real.cos (μ 1 - ν 1))) * (1 / (2 * Real.cos (μ 2 - ν 0))) : ℝ) : ℂ) =
        ((2 * Real.sin (μ 1 - μ 0) * (2 * Real.sin (μ 2 - μ 0)) * (2 * Real.sin (μ 2 - μ 1)) *
          (2 * Real.sin (ν 0 - ν 1) * (2 * Real.sin (ν 0 - ν 2)) * (2 * Real.sin (ν 1 - ν 2))) /
          (2 * Real.cos (μ 0 - ν 0) * (2 * Real.cos (μ 0 - ν 1)) * (2 * Real.cos (μ 0 - ν 2)) *
           (2 * Real.cos (μ 1 - ν 0) * (2 * Real.cos (μ 1 - ν 1)) * (2 * Real.cos (μ 1 - ν 2))) *
           (2 * Real.cos (μ 2 - ν 0) * (2 * Real.cos (μ 2 - ν 1)) * (2 * Real.cos (μ 2 - ν 2)))) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one]
      rw [two_cos_sub (μ 0) (ν 0), two_cos_sub (μ 0) (ν 1), two_cos_sub (μ 0) (ν 2),
        two_cos_sub (μ 1) (ν 0), two_cos_sub (μ 1) (ν 1), two_cos_sub (μ 1) (ν 2),
        two_cos_sub (μ 2) (ν 0), two_cos_sub (μ 2) (ν 1), two_cos_sub (μ 2) (ν 2),
        two_sin_sub (μ 1) (μ 0), two_sin_sub (μ 2) (μ 0), two_sin_sub (μ 2) (μ 1),
        two_sin_sub (ν 0) (ν 1), two_sin_sub (ν 0) (ν 2), two_sin_sub (ν 1) (ν 2)]
      let a0 := Complex.exp (Complex.I * μ 0)
      let a1 := Complex.exp (Complex.I * μ 1)
      let a2 := Complex.exp (Complex.I * μ 2)
      let b0 := Complex.exp (Complex.I * ν 0)
      let b1 := Complex.exp (Complex.I * ν 1)
      let b2 := Complex.exp (Complex.I * ν 2)
      have hflip : ∀ r : ℝ, (r : ℂ) * Complex.I = Complex.I * (r : ℂ) := fun r => mul_comm _ _
      simp_rw [hflip] at hsum_ne ⊢
      have ha0 : a0 ≠ 0 := Complex.exp_ne_zero _
      have ha1 : a1 ≠ 0 := Complex.exp_ne_zero _
      have ha2 : a2 ≠ 0 := Complex.exp_ne_zero _
      have hb0 : b0 ≠ 0 := Complex.exp_ne_zero _
      have hb1 : b1 ≠ 0 := Complex.exp_ne_zero _
      have hb2 : b2 ≠ 0 := Complex.exp_ne_zero _
      have h00 := hsum_ne 0 0; have h01 := hsum_ne 0 1; have h02 := hsum_ne 0 2
      have h10 := hsum_ne 1 0; have h11 := hsum_ne 1 1; have h12 := hsum_ne 1 2
      have h20 := hsum_ne 2 0; have h21 := hsum_ne 2 1; have h22 := hsum_ne 2 2
      have hI6 : Complex.I ^ 6 = -1 := by
        calc Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
        _ = (-1) ^ 3 := by rw [Complex.I_sq]
        _ = -1 := by norm_num
      change _ = _
      field_simp [a0, a1, a2, b0, b1, b2, ha0, ha1, ha2, hb0, hb1, hb2,
        h00, h01, h02, h10, h11, h12, h20, h21, h22]
      rw [hI6]
      ring
    have hr :
        1 / (2 * Real.cos (μ 0 - ν 0)) * (1 / (2 * Real.cos (μ 1 - ν 1))) * (1 / (2 * Real.cos (μ 2 - ν 2))) -
        1 / (2 * Real.cos (μ 0 - ν 0)) * (1 / (2 * Real.cos (μ 1 - ν 2))) * (1 / (2 * Real.cos (μ 2 - ν 1))) -
        1 / (2 * Real.cos (μ 0 - ν 1)) * (1 / (2 * Real.cos (μ 1 - ν 0))) * (1 / (2 * Real.cos (μ 2 - ν 2))) +
        1 / (2 * Real.cos (μ 0 - ν 1)) * (1 / (2 * Real.cos (μ 1 - ν 2))) * (1 / (2 * Real.cos (μ 2 - ν 0))) +
        1 / (2 * Real.cos (μ 0 - ν 2)) * (1 / (2 * Real.cos (μ 1 - ν 0))) * (1 / (2 * Real.cos (μ 2 - ν 1))) -
        1 / (2 * Real.cos (μ 0 - ν 2)) * (1 / (2 * Real.cos (μ 1 - ν 1))) * (1 / (2 * Real.cos (μ 2 - ν 0))) =
        2 * Real.sin (μ 1 - μ 0) * (2 * Real.sin (μ 2 - μ 0)) * (2 * Real.sin (μ 2 - μ 1)) *
        (2 * Real.sin (ν 0 - ν 1) * (2 * Real.sin (ν 0 - ν 2)) * (2 * Real.sin (ν 1 - ν 2))) /
        (2 * Real.cos (μ 0 - ν 0) * (2 * Real.cos (μ 0 - ν 1)) * (2 * Real.cos (μ 0 - ν 2)) *
         (2 * Real.cos (μ 1 - ν 0) * (2 * Real.cos (μ 1 - ν 1)) * (2 * Real.cos (μ 1 - ν 2))) *
         (2 * Real.cos (μ 2 - ν 0) * (2 * Real.cos (μ 2 - ν 1)) * (2 * Real.cos (μ 2 - ν 2)))) := by
      exact_mod_cast hcast
    simp only [one_div, _root_.mul_inv_rev] at hr ⊢
    convert hr using 1 <;> ring

import OMAStatements.S_mo_165108
import Mathlib

open OMA.S_mo_165108

theorem OMA.solution : type_of% @OMA.S_mo_165108.main := by
  intro x y z
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω3 : ω ^ 3 = 1 := by
    change Complex.exp (2 * Real.pi * Complex.I / 3) ^ 3 = 1
    rw [← Complex.exp_nat_mul]
    rw [show (3 : ℕ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by push_cast; ring]
    exact Complex.exp_two_pi_mul_I
  have hωne : ω ≠ 1 := by
    intro h1
    have hre := congrArg Complex.re h1
    have : ω.re = Real.cos (2 * Real.pi / 3) := by
      rw [show ω = Complex.exp (↑(2 * Real.pi / 3) * Complex.I) by
        change Complex.exp (2 * Real.pi * Complex.I / 3) = _
        congr 1; push_cast; ring]
      exact Complex.exp_ofReal_mul_I_re _
    rw [this] at hre
    have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [hcos] at hre
    norm_num at hre
  have hωsum : ω ^ 2 + ω + 1 = 0 := by
    have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
      calc (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hω3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hωne)
  have hω2 : ω ^ 2 = -ω - 1 := by linear_combination hωsum
  simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul]
  change (x ^ 3 + y ^ 3 + z ^ 3) ^ 3 - 27 * x ^ 3 * y ^ 3 * z ^ 3 =
    (x + y + z) * (x + y + ω * z) * (x + y + ω ^ 2 * z) *
    ((x + ω * y + z) * (x + ω * y + ω * z) * (x + ω * y + ω ^ 2 * z)) *
    ((x + ω ^ 2 * y + z) * (x + ω ^ 2 * y + ω * z) * (x + ω ^ 2 * y + ω ^ 2 * z))
  have hcube : ∀ a b : ℂ, a * (a + b) * 1 = a * (a + b) := fun _ _ => mul_one _
  have hfactor : ∀ u v : ℂ, (u + v) * (u + ω * v) * (u + ω ^ 2 * v) = u ^ 3 + v ^ 3 := by
    intro u v
    calc (u + v) * (u + ω * v) * (u + ω ^ 2 * v)
        = u ^ 3 + (1 + ω + ω ^ 2) * u ^ 2 * v + (ω + ω ^ 2 + ω ^ 3) * u * v ^ 2 + ω ^ 3 * v ^ 3 := by ring
      _ = u ^ 3 + v ^ 3 := by rw [hω3, hω2]; ring
  rw [hfactor (x + y) z, hfactor (x + ω * y) z, hfactor (x + ω ^ 2 * y) z]
  symm
  calc ((x + y) ^ 3 + z ^ 3) * ((x + ω * y) ^ 3 + z ^ 3) * ((x + ω ^ 2 * y) ^ 3 + z ^ 3)
      = ((x + y) ^ 3 + z ^ 3) * (((x + ω * y) ^ 3 + z ^ 3) * ((x + ω ^ 2 * y) ^ 3 + z ^ 3)) := by ring
    _ = (x ^ 3 + y ^ 3 + z ^ 3) ^ 3 - 27 * x ^ 3 * y ^ 3 * z ^ 3 := by
        ring_nf
        simp only [show ω ^ 3 = 1 from hω3, show ω ^ 4 = ω by rw [pow_succ, hω3, one_mul],
          show ω ^ 5 = ω ^ 2 by rw [show (5:ℕ) = 3 + 2 by rfl, pow_add, hω3, one_mul],
          show ω ^ 6 = 1 by rw [show (6:ℕ) = 3 * 2 by rfl, pow_mul, hω3, one_pow],
          show ω ^ 7 = ω by rw [show (7:ℕ) = 3 * 2 + 1 by rfl, pow_add, pow_mul, hω3, one_pow, one_mul, pow_one],
          show ω ^ 8 = ω ^ 2 by rw [show (8:ℕ) = 3 * 2 + 2 by rfl, pow_add, pow_mul, hω3, one_pow, one_mul],
          show ω ^ 9 = 1 by rw [show (9:ℕ) = 3 * 3 by rfl, pow_mul, hω3, one_pow]]
        rw [hω2]; ring

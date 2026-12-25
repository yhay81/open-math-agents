import OMAStatements.S_mo_71856
import Mathlib

private theorem euler_factor_eq (p : Nat.Primes) :
    (1 - (p : ℂ) ^ (-(6 : ℂ))) * ((1 - (p : ℂ) ^ (-(2 : ℂ)))⁻¹ * (1 - (p : ℂ) ^ (-(3 : ℂ)))⁻¹) =
      1 - 1 / ((p : ℂ) - (p : ℂ) ^ 2) := by
  have hp2 : 2 ≤ (p : ℕ) := p.2.two_le
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : (p : ℕ) ≠ 0)
  have hp1R : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < (p : ℕ))
  have hpm1 : (p : ℂ) - 1 ≠ 0 := by
    intro h; have h1 : (p : ℂ) = 1 := sub_eq_zero.mp h
    have h2 : (p : ℝ) = 1 := by exact_mod_cast h1
    linarith
  have h1mp : 1 - (p : ℂ) ≠ 0 := fun h => hpm1 (by linear_combination -h)
  have hpp1 : (p : ℂ) + 1 ≠ 0 := by
    intro h; have h1 : (p : ℂ) = -1 := eq_neg_of_add_eq_zero_left h
    have h2 : (p : ℝ) = -1 := by exact_mod_cast h1
    linarith
  have hp2m1 : (p : ℂ) ^ 2 - 1 ≠ 0 := by
    rw [show (p : ℂ) ^ 2 - 1 = ((p : ℂ) - 1) * ((p : ℂ) + 1) by ring]
    exact mul_ne_zero hpm1 hpp1
  have hp3m1 : (p : ℂ) ^ 3 - 1 ≠ 0 := by
    intro h
    have h1 : (p : ℂ) ^ 3 = 1 := sub_eq_zero.mp h
    have h2 : (p : ℝ) ^ 3 = 1 := by exact_mod_cast h1
    have h3 : (1 : ℝ) < (p : ℝ) ^ 3 := one_lt_pow₀ hp1R (by norm_num)
    linarith
  have hden : (p : ℂ) - (p : ℂ) ^ 2 ≠ 0 := by
    rw [show (p : ℂ) - (p : ℂ) ^ 2 = -(p : ℂ) * ((p : ℂ) - 1) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr hp_ne) hpm1
  have hcpow : ∀ k : ℕ, (p : ℂ) ^ (-(k : ℂ)) = ((p : ℂ) ^ k)⁻¹ := fun k => by
    rw [Complex.cpow_neg, Complex.cpow_natCast]
  rw [show (6 : ℂ) = ((6 : ℕ) : ℂ) by norm_num,
      show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
      show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num,
      hcpow 6, hcpow 2, hcpow 3]
  have hd2 : 1 - ((p : ℂ) ^ 2)⁻¹ ≠ 0 := by
    rw [show 1 - ((p : ℂ) ^ 2)⁻¹ = ((p : ℂ) ^ 2 - 1) / (p : ℂ) ^ 2 by field_simp [hp_ne]]
    exact div_ne_zero hp2m1 (pow_ne_zero 2 hp_ne)
  have hd3 : 1 - ((p : ℂ) ^ 3)⁻¹ ≠ 0 := by
    rw [show 1 - ((p : ℂ) ^ 3)⁻¹ = ((p : ℂ) ^ 3 - 1) / (p : ℂ) ^ 3 by field_simp [hp_ne]]
    exact div_ne_zero hp3m1 (pow_ne_zero 3 hp_ne)
  field_simp [hp_ne, hpm1, h1mp, hpp1, hp2m1, hp3m1, hden, hd2, hd3]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_71856.main := by
  have hz2 : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := riemannZeta_two
  have hb6 : bernoulli 6 = 1 / 42 := by
    have h0 : bernoulli' 0 = 1 := by simp
    have h1 : bernoulli' 1 = 1 / 2 := by simp
    have h2 : bernoulli' 2 = 1 / 6 := bernoulli'_two
    have h3 : bernoulli' 3 = 0 := bernoulli'_three
    have h4 : bernoulli' 4 = -1 / 30 := bernoulli'_four
    have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num)]
    have hrec : ∑ k ∈ Finset.range 7, ((7 : ℕ).choose k : ℚ) * bernoulli' k = 7 := by
      have := sum_bernoulli' 7
      simpa using this
    norm_num [Finset.sum_range_succ, Nat.choose, h0, h1, h2, h3, h4, h5] at hrec
    linarith
  have hz6 : riemannZeta 6 = (Real.pi : ℂ) ^ 6 / 945 := by
    have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
    norm_num [hb6, Nat.factorial] at h
    convert h using 1
    ring
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hz2_ne : riemannZeta 2 ≠ 0 := by rw [hz2]; exact div_ne_zero (pow_ne_zero 2 hpi_ne) (by norm_num)
  have hz6_ne : riemannZeta 6 ≠ 0 := by rw [hz6]; exact div_ne_zero (pow_ne_zero 6 hpi_ne) (by norm_num)
  have h2 : HasProd (fun p : Nat.Primes => (1 - (p : ℂ) ^ (-(2 : ℂ)))⁻¹) (riemannZeta 2) :=
    riemannZeta_eulerProduct_hasProd (by norm_num)
  have h3 : HasProd (fun p : Nat.Primes => (1 - (p : ℂ) ^ (-(3 : ℂ)))⁻¹) (riemannZeta 3) :=
    riemannZeta_eulerProduct_hasProd (by norm_num)
  have h6 : HasProd (fun p : Nat.Primes => (1 - (p : ℂ) ^ (-(6 : ℂ)))⁻¹) (riemannZeta 6) :=
    riemannZeta_eulerProduct_hasProd (by norm_num)
  have h6inv : HasProd (fun p : Nat.Primes => 1 - (p : ℂ) ^ (-(6 : ℂ))) (riemannZeta 6)⁻¹ := by
    simpa only [inv_inv] using h6.inv₀ hz6_ne
  have hprod : HasProd (fun p : Nat.Primes => 1 - 1 / ((p : ℂ) - (p : ℂ) ^ 2))
      ((riemannZeta 6)⁻¹ * (riemannZeta 2 * riemannZeta 3)) :=
    (h6inv.mul (h2.mul h3)).congr_fun fun p => (euler_factor_eq p).symm
  rw [hprod.tprod_eq, hz2, hz6]
  field_simp [hpi_ne]
  ring

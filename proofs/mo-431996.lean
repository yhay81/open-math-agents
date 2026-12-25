import OMAStatements.S_mo_431996
import Mathlib

open OMA.S_mo_431996 in
theorem OMA.solution : type_of% @OMA.S_mo_431996.main := by
  intro n a b c s ha hb hc hab hs0 hs1
  apply Finset.sum_le_sum
  intro i _
  have hai : 0 ≤ a i := ha i
  have hbi : 0 ≤ b i := hb i
  have hci : 0 ≤ c i := hc i
  have habi : a i + b i = 1 := hab i
  have hca_nonneg : 0 ≤ c i * a i * c i := by positivity
  by_cases hc0 : c i = 0
  · simp [hc0, Real.zero_rpow (by linarith : 1 + s ≠ 0)]
  by_cases hb0 : b i = 0
  · simp [hb0, Real.zero_rpow (by linarith : s ≠ 0)]
  by_cases ha0 : a i = 0
  · simp [ha0, Real.zero_rpow (by linarith : 1 + s ≠ 0)]
  have hap : 0 < a i := lt_of_le_of_ne hai (Ne.symm ha0)
  have hbp : 0 < b i := lt_of_le_of_ne hbi (Ne.symm hb0)
  have hcp : 0 < c i := lt_of_le_of_ne hci (Ne.symm hc0)
  have ha1 : a i ≤ 1 := by linarith
  have hb1 : b i ≤ 1 := by linarith
  have hca_eq : c i * a i * c i = c i ^ 2 * a i := by ring
  have hcb_eq : c i * b i * c i = c i ^ 2 * b i := by ring
  rw [hca_eq, hcb_eq, Real.rpow_add (by positivity : 0 < c i ^ 2 * a i), Real.rpow_one,
    Real.mul_rpow (by positivity) (le_of_lt hap),
    Real.mul_rpow (by positivity) (le_of_lt hbp)]
  have h1 : (a i) ^ s ≤ 1 := Real.rpow_le_one (le_of_lt hap) ha1 (le_of_lt hs0)
  have h2 : b i ≤ (b i) ^ s := by
    have := Real.rpow_le_rpow_of_exponent_ge hbp hb1 (le_of_lt hs1)
    rwa [Real.rpow_one] at this
  have hprod : (a i) ^ s * b i ≤ (b i) ^ s := by
    calc (a i) ^ s * b i ≤ 1 * b i := mul_le_mul_of_nonneg_right h1 (le_of_lt hbp)
      _ = b i := one_mul _
      _ ≤ (b i) ^ s := h2
  have hfac : 0 ≤ (c i ^ 2 * a i) * (c i ^ 2) ^ s := by positivity
  calc (c i ^ 2 * a i) * ((c i ^ 2) ^ s * (a i) ^ s) * b i
      = ((c i ^ 2 * a i) * (c i ^ 2) ^ s) * ((a i) ^ s * b i) := by ring
    _ ≤ ((c i ^ 2 * a i) * (c i ^ 2) ^ s) * (b i) ^ s := mul_le_mul_of_nonneg_left hprod hfac
    _ = (c i ^ 2) ^ s * (b i) ^ s * (c i ^ 2 * a i) := by ring

import OMAStatements.S_mo_44152
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

-- Problem: Flat connections with logarithmic poles and p-adic parallel transport (MathOverflow 44152)
-- Verifies the derivative recurrence and exact truncation identity for the Taylor series.

open OMA.S_mo_44152 in
theorem OMA.solution : type_of% @OMA.S_mo_44152.main := by
  intro K _ _ q q' hq
  refine ⟨?_, ?_, ?_⟩
  · simp [derivCoeff]
  · intro n hn
    cases n with
    | zero => exact absurd hn (by omega)
    | succ m =>
      simp only [derivCoeff, Nat.factorial_succ, Nat.cast_mul, pow_succ, mul_inv]
      ring
  · intro N
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_pos : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    cases i with
    | zero => exact absurd hi_pos (by omega)
    | succ m =>
      have hm1 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hfac : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hq_pow : q ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hq
      have hdiff : q' - q = (-1 : K) * q * (1 - q' * q⁻¹) := by
        field_simp [hq]
        ring
      have hpow : (q' - q) ^ (m + 1) =
          (-1 : K) ^ (m + 1) * q ^ (m + 1) * (1 - q' * q⁻¹) ^ (m + 1) := by
        rw [hdiff, mul_pow, mul_pow]
      have hsign : (-1 : K) ^ m * (-1 : K) ^ (m + 1) = -1 := by
        rw [← pow_add]
        have h2 : m + (m + 1) = 2 * m + 1 := by omega
        rw [h2, pow_succ, pow_mul]
        have hsq : (-1 : K) ^ 2 = 1 := by ring
        rw [hsq, one_pow, one_mul]
      simp only [derivCoeff, Nat.factorial_succ, Nat.cast_mul]
      rw [hpow]
      calc
        ((-1 : K) ^ m * (m.factorial : K) * (q ^ (m + 1))⁻¹ /
            (((m + 1 : ℕ) : K) * (m.factorial : K))) *
            ((-1 : K) ^ (m + 1) * q ^ (m + 1) * (1 - q' * q⁻¹) ^ (m + 1))
          = (((-1 : K) ^ m * (-1 : K) ^ (m + 1)) *
              ((m.factorial : K) / (m.factorial : K)) *
              ((q ^ (m + 1))⁻¹ * q ^ (m + 1))) *
              ((1 - q' * q⁻¹) ^ (m + 1) / ((m + 1 : ℕ) : K)) := by ring
        _ = (-1 * 1 * 1) * ((1 - q' * q⁻¹) ^ (m + 1) / ((m + 1 : ℕ) : K)) := by
            rw [hsign, div_self hfac, inv_mul_cancel₀ hq_pow]
        _ = -((1 - q' * q⁻¹) ^ (m + 1) / ((m + 1 : ℕ) : K)) := by ring

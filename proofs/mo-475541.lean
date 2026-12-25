import OMAStatements.S_mo_475541
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_475541.main := by
  intro R _ _ m n a x y
  unfold OMA.S_mo_475541.gamma
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (n.factorial : R) = algebraMap ℚ R (n.factorial : ℚ) by simp]
    rw [← mul_assoc, ← map_mul]
    have hf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [show (n.factorial : ℚ) * (1 / (n.factorial : ℚ)) = 1 by field_simp [hf], map_one, one_mul]
  · rw [mul_pow]; ring
  · rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hch : (Nat.choose n i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) = (n.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    have hfi : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hfni : ((n - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))
    have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hq : 1 / (n.factorial : ℚ) * (Nat.choose n i : ℚ) =
        1 / (i.factorial : ℚ) * (1 / ((n - i).factorial : ℚ)) := by
      field_simp [hfi, hfni, hfn]
      linarith
    calc algebraMap ℚ R (1 / (n.factorial : ℚ)) * (x ^ i * y ^ (n - i) * (Nat.choose n i : R))
        = (algebraMap ℚ R (1 / (n.factorial : ℚ)) * algebraMap ℚ R (Nat.choose n i : ℚ)) * (x ^ i * y ^ (n - i)) := by
            rw [map_natCast]; ring
      _ = (algebraMap ℚ R (1 / (i.factorial : ℚ)) * algebraMap ℚ R (1 / ((n - i).factorial : ℚ))) * (x ^ i * y ^ (n - i)) := by
            rw [← map_mul, hq, map_mul]
      _ = (algebraMap ℚ R (1 / (i.factorial : ℚ)) * x ^ i) *
            (algebraMap ℚ R (1 / ((n - i).factorial : ℚ)) * y ^ (n - i)) := by ring
  · have hch : (Nat.choose (m + n) m : ℚ) * (m.factorial : ℚ) * (n.factorial : ℚ) = ((m + n).factorial : ℚ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m n)
      rw [Nat.add_sub_cancel_left] at h
      exact_mod_cast h
    have hfm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfmn : ((m + n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + n))
    have hq : 1 / (m.factorial : ℚ) * (1 / (n.factorial : ℚ)) =
        (Nat.choose (m + n) m : ℚ) * (1 / ((m + n).factorial : ℚ)) := by
      field_simp [hfm, hfn, hfmn]
      linarith
    calc (algebraMap ℚ R (1 / (m.factorial : ℚ)) * x ^ m) *
            (algebraMap ℚ R (1 / (n.factorial : ℚ)) * x ^ n)
        = algebraMap ℚ R (1 / (m.factorial : ℚ) * (1 / (n.factorial : ℚ))) * (x ^ m * x ^ n) := by
            rw [map_mul]; ring
      _ = algebraMap ℚ R ((Nat.choose (m + n) m : ℚ) * (1 / ((m + n).factorial : ℚ))) * x ^ (m + n) := by
            rw [hq, ← pow_add]
      _ = (Nat.choose (m + n) m : R) * (algebraMap ℚ R (1 / ((m + n).factorial : ℚ)) * x ^ (m + n)) := by
            rw [map_mul, map_natCast]; ring
  · rw [mul_pow, ← map_pow, ← pow_mul, mul_comm n m]
    have hfm : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfmn : ((m * n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m * n))
    have hq : 1 / (m.factorial : ℚ) * (1 / (n.factorial : ℚ)) ^ m =
        ((m * n).factorial : ℚ) / ((m.factorial : ℚ) * (n.factorial : ℚ) ^ m) *
          (1 / ((m * n).factorial : ℚ)) := by
      field_simp [hfm, hfn, hfmn]
      rw [← mul_pow, one_div_mul_cancel hfn, one_pow]
    calc algebraMap ℚ R (1 / (m.factorial : ℚ)) * (algebraMap ℚ R ((1 / (n.factorial : ℚ)) ^ m) * x ^ (m * n))
        = algebraMap ℚ R (1 / (m.factorial : ℚ) * (1 / (n.factorial : ℚ)) ^ m) * x ^ (m * n) := by
            rw [map_mul]; ring
      _ = algebraMap ℚ R (((m * n).factorial : ℚ) / ((m.factorial : ℚ) * (n.factorial : ℚ) ^ m) *
            (1 / ((m * n).factorial : ℚ))) * x ^ (m * n) := by rw [hq]
      _ = algebraMap ℚ R (((m * n).factorial : ℚ) / ((m.factorial : ℚ) * (n.factorial : ℚ) ^ m)) *
            (algebraMap ℚ R (1 / ((m * n).factorial : ℚ)) * x ^ (m * n)) := by rw [map_mul]; ring

import OMAStatements.S_mo_194409
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_194409.main := by
  have hnorm_one : ∀ (w : ℂ) (k : ℕ), 0 < k → w ^ k = 1 → star w = w ^ (k - 1) := by
    intro w k hk hw
    have hn : ‖w‖ = 1 := by
      have h1 : ‖w‖ ^ k = 1 := by rw [← norm_pow, hw, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) hk.ne').mp h1
    have hmul : star w * w = 1 := by
      rw [mul_comm]
      change w * (starRingEnd ℂ) w = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
      norm_num
    have hpow : w * w ^ (k - 1) = 1 := by
      rw [← pow_succ', show k - 1 + 1 = k by omega, hw]
    calc star w = star w * 1 := (mul_one _).symm
      _ = star w * (w * w ^ (k - 1)) := by rw [hpow]
      _ = (star w * w) * w ^ (k - 1) := by ring
      _ = w ^ (k - 1) := by rw [hmul, one_mul]
  refine ⟨?_, ?_⟩
  · intro w hw
    by_cases h1 : w = 1
    · refine ⟨9, ?_⟩; subst h1; norm_num
    · refine ⟨2, ?_⟩
      have hsum : w ^ 6 + w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0 := by
        have hfac : (w - 1) * (w ^ 6 + w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w + 1) = w ^ 7 - 1 := by ring
        rw [hw, sub_self] at hfac
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h1)
      have hsw : star w = w ^ 6 := hnorm_one w 7 (by norm_num) hw
      have hC : ((‖w ^ 3 + w + 1‖ ^ 2 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        change (w ^ 3 + w + 1) * star (w ^ 3 + w + 1) = 2
        have hconj : star (w ^ 3 + w + 1) = (w ^ 6) ^ 3 + w ^ 6 + 1 := by
          simp only [star_add, star_pow, star_one, hsw]
        rw [hconj]
        have h18 : (w ^ 6) ^ 3 = w ^ 4 := by
          calc (w ^ 6) ^ 3 = (w ^ 7) ^ 2 * w ^ 4 := by ring
            _ = w ^ 4 := by rw [hw]; ring
        have h9 : w ^ 9 = w ^ 2 := by
          calc w ^ 9 = w ^ 7 * w ^ 2 := by ring
            _ = w ^ 2 := by rw [hw]; ring
        rw [h18]
        linear_combination hsum + 2 * hw + h9
      simpa using Complex.ofReal_injective hC
  · intro w hw
    by_cases h1 : w = 1
    · refine ⟨16, ?_⟩; subst h1; norm_num
    · refine ⟨3, ?_⟩
      have hsum : w ^ 12 + w ^ 11 + w ^ 10 + w ^ 9 + w ^ 8 + w ^ 7 +
          w ^ 6 + w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w + 1 = 0 := by
        have hfac : (w - 1) * (w ^ 12 + w ^ 11 + w ^ 10 + w ^ 9 + w ^ 8 + w ^ 7 +
            w ^ 6 + w ^ 5 + w ^ 4 + w ^ 3 + w ^ 2 + w + 1) = w ^ 13 - 1 := by ring
        rw [hw, sub_self] at hfac
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h1)
      have hsw : star w = w ^ 12 := hnorm_one w 13 (by norm_num) hw
      have hC : ((‖w ^ 6 + w ^ 5 + w ^ 2 + 1‖ ^ 2 : ℝ) : ℂ) = ((3 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        change (w ^ 6 + w ^ 5 + w ^ 2 + 1) * star (w ^ 6 + w ^ 5 + w ^ 2 + 1) = 3
        have hconj : star (w ^ 6 + w ^ 5 + w ^ 2 + 1) =
            (w ^ 12) ^ 6 + (w ^ 12) ^ 5 + (w ^ 12) ^ 2 + 1 := by
          simp only [star_add, star_pow, star_one, hsw]
        rw [hconj]
        have hp : ∀ a b : ℕ, w ^ (13 * a + b) = w ^ b := by
          intro a b; rw [pow_add, pow_mul, hw, one_pow, one_mul]
        have h72 : (w ^ 12) ^ 6 = w ^ 7 := by
          calc (w ^ 12) ^ 6 = w ^ (13 * 5 + 7) := by ring
            _ = w ^ 7 := hp 5 7
        have h60 : (w ^ 12) ^ 5 = w ^ 8 := by
          calc (w ^ 12) ^ 5 = w ^ (13 * 4 + 8) := by ring
            _ = w ^ 8 := hp 4 8
        have h24 : (w ^ 12) ^ 2 = w ^ 11 := by
          calc (w ^ 12) ^ 2 = w ^ (13 * 1 + 11) := by ring
            _ = w ^ 11 := hp 1 11
        have h14 : w ^ 14 = w := by
          calc w ^ 14 = w ^ 13 * w := by ring
            _ = w := by rw [hw, one_mul]
        have h16 : w ^ 16 = w ^ 3 := by
          calc w ^ 16 = w ^ 13 * w ^ 3 := by ring
            _ = w ^ 3 := by rw [hw, one_mul]
        have h17 : w ^ 17 = w ^ 4 := by
          calc w ^ 17 = w ^ 13 * w ^ 4 := by ring
            _ = w ^ 4 := by rw [hw, one_mul]
        rw [h72, h60, h24]
        linear_combination hsum + 3 * hw + h14 + h16 + h17
      simpa using Complex.ofReal_injective hC

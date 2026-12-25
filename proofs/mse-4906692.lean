import OMAStatements.S_mse_4906692
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4906692.main := by
  intro C s hC h
  have hbound : ∀ n : ℕ, 0 < n →
      OMA.S_mse_4906692.term n ≤ C⁻¹ ^ 2 * (n : ℝ) ^ (-(3 + 2 * s)) := by
    intro n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hsin_pos : 0 < |Real.sin n| :=
      lt_of_lt_of_le (by positivity) (h n hn)
    have hsq : (C * (n : ℝ) ^ s) ^ 2 ≤ (Real.sin n) ^ 2 := by
      have := h n hn
      have h1 : (C * (n : ℝ) ^ s) ^ 2 ≤ |Real.sin n| ^ 2 :=
        pow_le_pow_left₀ (by positivity) this 2
      rwa [sq_abs] at h1
    have hden_pos : 0 < (n : ℝ) ^ 3 * (C * (n : ℝ) ^ s) ^ 2 := by positivity
    calc OMA.S_mse_4906692.term n
        = 1 / ((n : ℝ) ^ 3 * (Real.sin n) ^ 2) := rfl
      _ ≤ 1 / ((n : ℝ) ^ 3 * (C * (n : ℝ) ^ s) ^ 2) :=
          one_div_le_one_div_of_le hden_pos (mul_le_mul_of_nonneg_left hsq (by positivity))
      _ = C⁻¹ ^ 2 * (n : ℝ) ^ (-(3 + 2 * s)) := by
          have hrp : ((n : ℝ) ^ s) ^ 2 = (n : ℝ) ^ (2 * s) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ s) 2, ← Real.rpow_mul hnR.le]
            ring_nf
          have h3 : (n : ℝ) ^ 3 = (n : ℝ) ^ (3 : ℝ) := by norm_cast
          rw [mul_pow, hrp, ← mul_assoc, mul_comm ((n : ℝ) ^ 3) (C ^ 2), mul_assoc, h3,
              ← Real.rpow_add hnR, one_div, mul_inv, Real.rpow_neg hnR.le, inv_pow]
  have hnn : ∀ n : ℕ, 0 ≤ OMA.S_mse_4906692.term n := fun n => by
    simp only [OMA.S_mse_4906692.term]; positivity
  constructor
  · intro hs
    have hexp : -(3 + 2 * s) < 0 := by linarith
    have htend : Filter.Tendsto (fun n : ℕ => C⁻¹ ^ 2 * (n : ℝ) ^ (-(3 + 2 * s)))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ => x ^ (-(3 + 2 * s))) Filter.atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      have h2 := h1.comp tendsto_natCast_atTop_atTop
      have h3 := h2.const_mul (C⁻¹ ^ 2)
      rw [mul_zero] at h3
      exact h3
    refine squeeze_zero' (Filter.Eventually.of_forall hnn) ?_ htend
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    exact hbound n hn
  · intro hs
    have hp : 1 < 3 + 2 * s := by linarith
    have hsum : Summable (fun n : ℕ => C⁻¹ ^ 2 * (n : ℝ) ^ (-(3 + 2 * s))) :=
      (Real.summable_nat_rpow.mpr (by linarith)).mul_left (C⁻¹ ^ 2)
    refine Summable.of_nonneg_of_le hnn (fun n => ?_) hsum
    · by_cases hn : n = 0
      · subst hn; simp [OMA.S_mse_4906692.term]; positivity
      · exact hbound n (Nat.pos_of_ne_zero hn)

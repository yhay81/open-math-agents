import OMAStatements.S_mse_511378
import Mathlib

open OMA.S_mse_511378

private lemma summable_z3 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 3) := by
  have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 3) := by
    exact Real.summable_one_div_nat_pow.mpr (by norm_num)
  exact (summable_nat_add_iff 1).mpr h |>.congr fun n => by
    rw [Nat.cast_add, Nat.cast_one]

theorem OMA.solution : type_of% @OMA.S_mse_511378.main := by
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 3) := summable_z3
  have hlo : (6 : ℝ) / 5 < zetaThree := by
    have hle : ∑ n ∈ Finset.range 18, 1 / ((n : ℝ) + 1) ^ 3 ≤ zetaThree := by
      unfold zetaThree
      exact hsum.sum_le_tsum (Finset.range 18) (fun n _ => by positivity)
    have hval : (6 : ℝ) / 5 < ∑ n ∈ Finset.range 18, 1 / ((n : ℝ) + 1) ^ 3 := by
      norm_num [Finset.sum_range_succ]
    linarith
  have hhi : zetaThree < (11 : ℝ) / 9 := by
    have hsplit : zetaThree = (∑ n ∈ Finset.range 3, 1 / ((n : ℝ) + 1) ^ 3) +
        ∑' n : ℕ, 1 / (((n + 3 : ℕ) : ℝ) + 1) ^ 3 := by
      unfold zetaThree
      exact (hsum.sum_add_tsum_nat_add 3).symm
    have htel_term : ∀ n : ℕ,
        1 / (((n + 3 : ℕ) : ℝ) + 1) ^ 3 ≤
          (1 / (2 * ((n : ℝ) + 3) * ((n : ℝ) + 4)) - 1 / (2 * ((n : ℝ) + 4) * ((n : ℝ) + 5))) := by
      intro n
      have hpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      have hpos4 : (0 : ℝ) < (n : ℝ) + 4 := by positivity
      have hpos5 : (0 : ℝ) < (n : ℝ) + 5 := by positivity
      have h1 : (((n + 3 : ℕ) : ℝ) + 1) = (n : ℝ) + 4 := by push_cast; ring
      rw [h1]
      have hdiff : 1 / (2 * ((n : ℝ) + 3) * ((n : ℝ) + 4)) -
          1 / (2 * ((n : ℝ) + 4) * ((n : ℝ) + 5)) =
          1 / (((n : ℝ) + 3) * ((n : ℝ) + 4) * ((n : ℝ) + 5)) := by
        field_simp; ring
      rw [hdiff]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have hsum_tail : Summable (fun n : ℕ => 1 / (((n + 3 : ℕ) : ℝ) + 1) ^ 3) :=
      (summable_nat_add_iff 3).mpr hsum
    have hsum_ub : Summable (fun n : ℕ =>
        1 / (2 * ((n : ℝ) + 3) * ((n : ℝ) + 4)) - 1 / (2 * ((n : ℝ) + 4) * ((n : ℝ) + 5))) := by
      have hfg : ∀ n : ℕ,
          1 / (2 * ((n : ℝ) + 3) * ((n : ℝ) + 4)) - 1 / (2 * ((n : ℝ) + 4) * ((n : ℝ) + 5)) =
            1 / (((n : ℝ) + 3) * ((n : ℝ) + 4) * ((n : ℝ) + 5)) := fun n => by field_simp; ring
      refine Summable.of_nonneg_of_le (fun n => by rw [hfg]; positivity)
        (fun n => ?_) hsum
      rw [hfg]
      have : ((n : ℝ) + 1) ^ 3 ≤ ((n : ℝ) + 3) * ((n : ℝ) + 4) * ((n : ℝ) + 5) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact one_div_le_one_div_of_le (by positivity) this
    have hle_tail : ∑' n : ℕ, 1 / (((n + 3 : ℕ) : ℝ) + 1) ^ 3 ≤ 1 / (2 * 3 * 4 : ℝ) := by
      have h1 : ∑' n : ℕ, 1 / (((n + 3 : ℕ) : ℝ) + 1) ^ 3 ≤
          ∑' n : ℕ, (1 / (2 * ((n : ℝ) + 3) * ((n : ℝ) + 4)) -
            1 / (2 * ((n : ℝ) + 4) * ((n : ℝ) + 5))) :=
        hsum_tail.tsum_le_tsum htel_term hsum_ub
      have h2 : ∀ N : ℕ, ∑ n ∈ Finset.range N,
          (1 / (2 * ((n : ℝ) + 3) * ((n : ℝ) + 4)) -
            1 / (2 * ((n : ℝ) + 4) * ((n : ℝ) + 5))) =
          1 / (2 * 3 * 4 : ℝ) - 1 / (2 * ((N : ℝ) + 3) * ((N : ℝ) + 4)) := by
        intro N
        induction N with
        | zero => norm_num
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]; push_cast; ring
      have h3 : ∑' n : ℕ, (1 / (2 * ((n : ℝ) + 3) * ((n : ℝ) + 4)) -
            1 / (2 * ((n : ℝ) + 4) * ((n : ℝ) + 5))) ≤ 1 / (2 * 3 * 4 : ℝ) := by
        refine le_of_tendsto hsum_ub.hasSum.tendsto_sum_nat ?_
        refine Filter.Eventually.of_forall fun N => ?_
        rw [h2 N]
        have : (0 : ℝ) ≤ 1 / (2 * ((N : ℝ) + 3) * ((N : ℝ) + 4)) := by positivity
        linarith
      linarith
    have hval : (∑ n ∈ Finset.range 3, 1 / ((n : ℝ) + 1) ^ 3) + 1 / (2 * 3 * 4 : ℝ) < (11 : ℝ) / 9 := by
      norm_num [Finset.sum_range_succ]
    linarith
  refine ⟨hlo, hhi, ?_⟩
  intro a b hb0 hble heq
  rw [heq] at hlo hhi
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb0
  have h1 : (6 : ℝ) * b < 5 * (a : ℝ) := by
    have := mul_lt_mul_of_pos_right hlo hbR; field_simp at this; linarith
  have h2 : (9 : ℝ) * (a : ℝ) < 11 * b := by
    have := mul_lt_mul_of_pos_right hhi hbR; field_simp at this; linarith
  have h1Z : (6 : ℤ) * b < 5 * a := by exact_mod_cast h1
  have h2Z : (9 : ℤ) * a < 11 * b := by exact_mod_cast h2
  interval_cases b <;> omega

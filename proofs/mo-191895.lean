import OMAStatements.S_mo_191895
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open OMA.S_mo_191895

theorem OMA.solution : type_of% @OMA.S_mo_191895.main := by
  intro E _ _ T n hT hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow : ∀ j : ℕ, ‖T ^ j‖ ≤ 1 := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [pow_succ]
      calc
        ‖T ^ k * T‖ ≤ ‖T ^ k‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * 1 := mul_le_mul ih hT (norm_nonneg T) zero_le_one
        _ = 1 := one_mul 1
  have htel : (T - 1) * cesaroAvg E T n = ((n : ℝ)⁻¹) • (T ^ n - 1) := by
    rw [cesaroAvg, mul_smul_comm]
    congr 1
    rw [Finset.mul_sum]
    have hterm : ∀ j : ℕ, (T - 1) * T ^ j = T ^ (j + 1) - T ^ j := by
      intro j
      rw [sub_mul, one_mul, pow_succ']
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun j => T ^ j) n, pow_zero]
  refine ⟨?_, ?_, htel, ?_⟩
  · rw [cesaroAvg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    calc
      (n : ℝ)⁻¹ * ‖∑ j ∈ Finset.range n, T ^ j‖
          ≤ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ‖T ^ j‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _j ∈ Finset.range n, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hpow j) (inv_nonneg.mpr hn_pos.le)
      _ = (n : ℝ)⁻¹ * (n : ℝ) := by simp
      _ = 1 := inv_mul_cancel₀ hn_pos.ne'
  · simp only [cesaroAvg, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_succ', ← pow_succ]
  · rw [htel, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn_pos.le),
      div_eq_inv_mul]
    have hsub : ‖T ^ n - 1‖ ≤ 2 := by
      calc
        ‖T ^ n - 1‖ ≤ ‖T ^ n‖ + ‖(1 : E →L[ℝ] E)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (hpow n) ContinuousLinearMap.norm_id_le
        _ = 2 := by norm_num
    exact mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hn_pos.le)

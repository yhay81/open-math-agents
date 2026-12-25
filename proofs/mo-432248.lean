import OMAStatements.S_mo_432248
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_432248.main := by
  intro E _ _ a b s t A B hst ha hb
  have hA : 0 ≤ A := by
    have h0 := ha 0
    simp only [Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have hB : 0 ≤ B := by
    have h0 := hb 0
    simp only [Nat.cast_zero, mul_zero, neg_zero, Real.rpow_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  let r : ℝ := (2 : ℝ) ^ (-(s + t))
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hbound : ∀ p : ℕ, ‖a p * b p‖ ≤ A * B * r ^ p := by
    intro p
    calc
      ‖a p * b p‖ ≤ ‖a p‖ * ‖b p‖ := norm_mul_le _ _
      _ ≤ (A * (2 : ℝ) ^ (-(s * (p : ℝ)))) * (B * (2 : ℝ) ^ (-(t * (p : ℝ)))) := by
        exact mul_le_mul (ha p) (hb p) (norm_nonneg _)
          (mul_nonneg hA (Real.rpow_nonneg (by norm_num) _))
      _ = A * B * ((2 : ℝ) ^ (-(s * (p : ℝ))) * (2 : ℝ) ^ (-(t * (p : ℝ)))) := by ring
      _ = A * B * (2 : ℝ) ^ (-(s * (p : ℝ)) + -(t * (p : ℝ))) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ = A * B * (2 : ℝ) ^ ((-(s + t)) * (p : ℝ)) := by congr 2; ring
      _ = A * B * r ^ p := by
        rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hgeom : Summable (fun p : ℕ => A * B * r ^ p) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left (A * B)
  have hsum_norm : Summable (fun p : ℕ => ‖a p * b p‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hgeom
  have hsum : Summable (fun p : ℕ => a p * b p) :=
    Summable.of_norm_bounded hgeom hbound
  refine ⟨hsum, ?_⟩
  calc
    ‖∑' p, a p * b p‖ ≤ ∑' p, ‖a p * b p‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' p, A * B * r ^ p := Summable.tsum_le_tsum hbound hsum_norm hgeom
    _ = A * B * ∑' p : ℕ, r ^ p := tsum_mul_left
    _ = A * B * (1 - r)⁻¹ := by rw [tsum_geometric_of_lt_one hr0 hr1]
    _ = A * B / (1 - r) := by rw [div_eq_mul_inv]

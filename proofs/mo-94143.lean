import OMAStatements.S_mo_94143
import Mathlib

open OMA.S_mo_94143 in
theorem OMA.solution : type_of% @OMA.S_mo_94143.main := by
  have hprod : ∀ k : ℕ, ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ)) =
      ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2) := by
    intro k
    have hsimp : ∀ l : ℕ, (1 : ℝ) - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ) = (2 : ℝ)⁻¹ ^ l := by
      intro l; ring
    simp_rw [hsimp]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), ih]
      have hd : 2 ∣ k * (k + 1) := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m * (2 * m + 1), by ring⟩
        · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
      have hd' : 2 ∣ (k + 1) * (k + 1 + 1) := by
        rcases Nat.even_or_odd (k + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact ⟨m * (k + 1 + 1), by rw [hm]; ring⟩
        · exact ⟨(k + 1) * (m + 1), by rw [show k + 1 + 1 = 2 * (m + 1) by omega]; ring⟩
      have hmul : 2 * ((k + 1) + k * (k + 1) / 2) = 2 * ((k + 1) * (k + 1 + 1) / 2) := by
        rw [Nat.mul_add, Nat.mul_div_cancel' hd, Nat.mul_div_cancel' hd']
        ring
      omega
  refine ⟨hprod, ?_⟩
  simp_rw [hprod]
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num))
  have hle : k ≤ k * (k + 1) / 2 := by
    have hd : 2 ∣ k * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (2 * m + 1), by ring⟩
      · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
    have : 2 * k ≤ 2 * (k * (k + 1) / 2) := by
      rw [Nat.mul_div_cancel' hd]
      cases k with
      | zero => simp
      | succ m => nlinarith
    omega
  exact pow_le_pow_of_le_one (by positivity) (by norm_num) hle

import OMAStatements.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24
import Mathlib

theorem OMA.solution :
    type_of% @OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.main := by
  have hdet : OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.basisMatrix.det = -2 := by
    decide
  refine ⟨by rw [hdet]; norm_num, ?_, by decide, ?_⟩
  · intro u v w hnz
    unfold OMA.S_wp_values_of_the_hermite_constants_for_dimensions_other_than_1_8_and_24.latticeNorm
    by_contra hlt
    push Not at hlt
    have hsum : (u + v) + (u + w) + (v + w) = 2 * (u + v + w) := by ring
    have hbd : ∀ t : ℤ, t ^ 2 ≤ 1 → t = -1 ∨ t = 0 ∨ t = 1 := fun t ht => by
      have : -1 ≤ t ∧ t ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      omega
    have hA := hbd (u + v) (by nlinarith [sq_nonneg (u + w), sq_nonneg (v + w)])
    have hB := hbd (u + w) (by nlinarith [sq_nonneg (u + v), sq_nonneg (v + w)])
    have hC := hbd (v + w) (by nlinarith [sq_nonneg (u + v), sq_nonneg (u + w)])
    have hzero : u + v = 0 ∧ u + w = 0 ∧ v + w = 0 := by
      rcases hA with A | A | A <;> rcases hB with B | B | B <;> rcases hC with C | C | C
      all_goals
        first
        | exact ⟨A, B, C⟩
        | (have : (u + v) ^ 2 + (u + w) ^ 2 + (v + w) ^ 2 ≥ 2 := by rw [A, B, C]; norm_num
           linarith)
        | omega
    omega
  · rw [hdet]
    norm_num
    calc (2 : ℝ) / (2 : ℝ) ^ ((2 : ℝ) / 3)
        = (2 : ℝ) ^ (1 : ℝ) / (2 : ℝ) ^ ((2 : ℝ) / 3) := by rw [Real.rpow_one]
      _ = (2 : ℝ) ^ ((1 : ℝ) - (2 : ℝ) / 3) := (Real.rpow_sub (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ = (2 : ℝ) ^ ((1 : ℝ) / 3) := by norm_num

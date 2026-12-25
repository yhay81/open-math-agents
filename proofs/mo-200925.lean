import OMAStatements.S_mo_200925
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_200925.main := by
  intro n a hn ha
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hterm : ∀ i j : Fin n, (a i j / Real.sqrt n) ^ 2 = (n : ℝ)⁻¹ := fun i j => by
    rw [div_pow, ha i j, hsq, one_div]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hne]

import OMAStatements.S_arxiv_2109_07985
import Mathlib

open OMA.S_arxiv_2109_07985

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_07985.main := by
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin 2) ℚ) K) :=
    IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) K
  have hq0 : q ≠ 0 := by
    intro hz
    have hX : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) = 0 := hinj (by simpa [q] using hz)
    have := congrArg (MvPolynomial.eval ![1, 0]) hX
    norm_num at this
  have ht0 : t ≠ 0 := by
    intro hz
    have hX : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) = 0 := hinj (by simpa [t] using hz)
    have := congrArg (MvPolynomial.eval ![0, 1]) hX
    norm_num at this
  have hqq : q - q⁻¹ ≠ 0 := by
    intro hz
    have h1 : q ^ 2 = 1 := by
      field_simp [hq0] at hz
      rw [mul_zero] at hz
      exact sub_eq_zero.mp hz
    have hX : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 = 1 := hinj (by simpa [q] using h1)
    have := congrArg (MvPolynomial.eval ![2, 1]) hX
    norm_num at this
  have hden : 1 + q ^ 6 * t ^ (-4 : ℤ) ≠ 0 := by
    intro hz
    have h1 : t ^ 4 + q ^ 6 = 0 := by
      have ht4 : t ^ 4 ≠ 0 := pow_ne_zero 4 ht0
      have : (1 + q ^ 6 * t ^ (-4 : ℤ)) * t ^ 4 = 0 := by rw [hz, zero_mul]
      rw [add_mul, one_mul, mul_assoc, ← zpow_natCast t 4, ← zpow_add₀ ht0] at this
      norm_num at this
      exact this
    have hX : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ 4 +
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 6 = 0 := hinj (by simpa [q, t] using h1)
    have := congrArg (MvPolynomial.eval ![1, 1]) hX
    norm_num at this
  have hq2 : q ^ 2 - 1 ≠ 0 := fun h => hqq (by
    field_simp [hq0]; rw [mul_zero]; exact h)
  have hqInt_m2 : qInt (-2) = -(q + q⁻¹) := by
    unfold qInt
    have h1 : q ^ (-2 : ℤ) = (q ^ 2)⁻¹ := zpow_neg_coe_of_pos q (by norm_num)
    have h2 : q ^ (-(-2 : ℤ)) = q ^ 2 := by norm_num
    rw [h1, h2]
    field_simp [hq0, hqq, hq2]
    ring
  have hqInt_m1 : qInt (-1) = -1 := by
    unfold qInt
    rw [zpow_neg_one, show (-(-1 : ℤ)) = 1 by norm_num, zpow_one]
    field_simp [hq0, hqq, hq2]
    ring
  have hC : cartanC2 = !![q * t⁻¹ + q⁻¹ * t, -(q + q⁻¹); -1, q ^ 2 * t⁻¹ + q ^ (-2 : ℤ) * t] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cartanC2, deformedCartan, hqInt_m2, hqInt_m1, zpow_neg_one, zpow_one]
  have hdet1 : cartanC2.det = q ^ 3 * t ^ (-2 : ℤ) + q ^ (-3 : ℤ) * t ^ 2 := by
    rw [hC, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons, Matrix.empty_val', Matrix.cons_val_fin_one]
    have hqn2 : q ^ (-2 : ℤ) = (q ^ 2)⁻¹ := zpow_neg_coe_of_pos q (by norm_num)
    have hqn3 : q ^ (-3 : ℤ) = (q ^ 3)⁻¹ := zpow_neg_coe_of_pos q (by norm_num)
    have htn2 : t ^ (-2 : ℤ) = (t ^ 2)⁻¹ := zpow_neg_coe_of_pos t (by norm_num)
    rw [hqn2, hqn3, htn2]
    field_simp [hq0, ht0]
    ring
  have hdet2 : cartanC2.det = q ^ (-3 : ℤ) * t ^ 2 * (1 + q ^ 6 * t ^ (-4 : ℤ)) := by
    rw [hdet1]
    have hqn3 : q ^ (-3 : ℤ) = (q ^ 3)⁻¹ := zpow_neg_coe_of_pos q (by norm_num)
    have htn2 : t ^ (-2 : ℤ) = (t ^ 2)⁻¹ := zpow_neg_coe_of_pos t (by norm_num)
    have htn4 : t ^ (-4 : ℤ) = (t ^ 4)⁻¹ := zpow_neg_coe_of_pos t (by norm_num)
    rw [hqn3, htn2, htn4]
    field_simp [hq0, ht0]
    ring
  have hinv : cartanC2⁻¹ = (q ^ 3 * t ^ (-2 : ℤ) / (1 + q ^ 6 * t ^ (-4 : ℤ))) •
      !![q ^ 2 * t⁻¹ + q ^ (-2 : ℤ) * t, q + q⁻¹; 1, q * t⁻¹ + q⁻¹ * t] := by
    let B : Matrix (Fin 2) (Fin 2) K := (q ^ 3 * t ^ (-2 : ℤ) / (1 + q ^ 6 * t ^ (-4 : ℤ))) •
      !![q ^ 2 * t⁻¹ + q ^ (-2 : ℤ) * t, q + q⁻¹; 1, q * t⁻¹ + q⁻¹ * t]
    have hmul : cartanC2 * B = 1 := by
      have hqn2 : q ^ (-2 : ℤ) = (q ^ 2)⁻¹ := zpow_neg_coe_of_pos q (by norm_num)
      have htn2 : t ^ (-2 : ℤ) = (t ^ 2)⁻¹ := zpow_neg_coe_of_pos t (by norm_num)
      have htn4 : t ^ (-4 : ℤ) = (t ^ 4)⁻¹ := zpow_neg_coe_of_pos t (by norm_num)
      have hden' : t ^ 4 + q ^ 6 ≠ 0 := by
        intro hz
        apply hden
        rw [htn4]
        field_simp [ht0]
        try rw [mul_zero]
        exact hz
      ext i j
      rw [hC]
      fin_cases i <;> fin_cases j <;>
        simp [B, Matrix.mul_apply, Fin.sum_univ_two, hqn2, htn2, htn4] <;>
        field_simp [hq0, ht0, hden, hden'] <;>
        ring
    exact (Matrix.inv_eq_right_inv hmul)
  exact ⟨hC, hdet1, hdet2, hinv⟩

import OMAStatements.S_mo_291746
import Mathlib

open OMA.S_mo_291746

theorem OMA.solution : type_of% @OMA.S_mo_291746.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ g k f
    refine ⟨?_, ?_, ?_⟩
    · funext h; simp [leftReg, rightReg, mul_assoc]
    · funext h; simp [tomitaJ]
    · funext h; simp [tomitaJ, leftReg, rightReg, mul_inv_rev]
  · intro G _ _ f₁ f₂ f
    have htr : conv f₁ f₂ 1 = conv f₂ f₁ 1 := by
      unfold conv
      calc ∑ x : G, f₁ x * f₂ (x⁻¹ * 1)
          = ∑ x : G, f₂ x⁻¹ * f₁ x := by
            apply Finset.sum_congr rfl; intro x _; rw [mul_one, mul_comm]
        _ = ∑ x : G, f₂ x * f₁ (x⁻¹ * 1) := by
            rw [← Equiv.sum_comp (Equiv.inv G) (fun x => f₂ x * f₁ (x⁻¹ * 1))]
            apply Finset.sum_congr rfl; intro x _; simp
    have hpos_eq : conv (tomitaJ f) f 1 = ∑ x : G, ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
      unfold conv tomitaJ
      rw [← Equiv.sum_comp (Equiv.inv G) (fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ))]
      apply Finset.sum_congr rfl; intro x _
      simp only [Equiv.inv_apply, mul_one, inv_inv, Complex.star_def]
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre : (conv (tomitaJ f) f 1).re = ∑ x : G, ‖f x‖ ^ 2 := by
      rw [hpos_eq, Complex.re_sum]
      apply Finset.sum_congr rfl; intro x _; exact Complex.ofReal_re _
    refine ⟨htr, hpos_eq, ?_, ?_⟩
    · rw [hre]; exact Finset.sum_nonneg fun x _ => sq_nonneg _
    · rw [hre, Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg _]
      constructor
      · intro h0; funext x
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (h0 x (Finset.mem_univ x)))
      · intro h0 x _; simp [h0]
  · intro G _ _ g f₁ f₂
    refine ⟨?_, ?_⟩
    · unfold leftReg
      exact Equiv.sum_comp (Equiv.mulLeft g⁻¹) (fun x => star (f₁ x) * f₂ x)
    · unfold tomitaJ
      calc ∑ x : G, star (star (f₁ x⁻¹)) * star (f₂ x⁻¹)
          = ∑ x : G, star (f₂ x⁻¹) * f₁ x⁻¹ := by
            apply Finset.sum_congr rfl; intro x _; rw [star_star, mul_comm]
        _ = ∑ x : G, star (f₂ x) * f₁ x :=
            Equiv.sum_comp (Equiv.inv G) (fun x => star (f₂ x) * f₁ x)

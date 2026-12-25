import OMAStatements.S_mo_456242
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_456242.main := by
  intro R _ I hsq
  constructor
  · intro x hx y hy
    constructor
    · have hxx := hsq x hx x hx
      linear_combination -hxx
    · have hxy := hsq x hx y hy
      linear_combination hxy
  · intro n A B hA hB
    have hAB : A * B = 0 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun k _ ↦ hsq (A i k) (hA i k) (B k j) (hB k j)
    have hAA : A * A = 0 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun k _ ↦ hsq (A i k) (hA i k) (A k j) (hA k j)
    have hBA : B * A = 0 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun k _ ↦ hsq (B i k) (hB i k) (A k j) (hA k j)
    refine ⟨hAB, ?_, ?_, ?_⟩
    · noncomm_ring [hAA]
    · noncomm_ring [hAB]
    · rw [show (1 + A) * (1 + B) = 1 + (A + B) by noncomm_ring [hAB],
          show (1 + B) * (1 + A) = 1 + (B + A) by noncomm_ring [hBA], add_comm A B]

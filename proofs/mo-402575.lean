import OMAStatements.S_mo_402575
import Mathlib

open OMA.S_mo_402575 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_402575.main := by
  intro r hr0 hr1
  have hden : 1 - r ^ 2 ≠ 0 := by nlinarith
  have h1r : 1 + r ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      (field_simp [hden]; ring)
  · simp [Fin.sum_univ_two]
    field_simp [hden, h1r]
    ring
  · simp [Fin.sum_univ_two]
    have hsum : (1 - r ^ 2)⁻¹ + -r / (1 - r ^ 2) + (-r / (1 - r ^ 2) + (1 - r ^ 2)⁻¹) =
        2 / (1 + r) := by
      field_simp [hden, h1r]; ring
    rw [hsum, div_le_iff₀ (by linarith : 0 < 1 + r)]
    linarith

import OMAStatements.S_mo_280467
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

theorem OMA.solution : type_of% @OMA.S_mo_280467.main := by
  intro A _ a
  have hnotmem : (-1 : ℝ) ∉ spectrum ℝ (star a * a) := by
    intro hmem
    have hnn : (0 : ℝ) ≤ (-1 : ℝ) := spectrum_star_mul_self_nonneg (-1) hmem
    norm_num at hnn
  rw [spectrum.notMem_iff] at hnotmem
  have heq : algebraMap ℝ A (-1) - star a * a = -(1 + star a * a) := by
    rw [map_neg, map_one, neg_add, sub_eq_add_neg]
  rw [heq] at hnotmem
  simpa using hnotmem.neg

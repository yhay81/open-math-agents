import OMAStatements.S_mo_263432
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_263432.main := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro x y h
    refine ⟨by nlinarith [sq_nonneg (y - 1 / 2)], by nlinarith [sq_nonneg (y - 1 / 2)],
      by nlinarith [sq_nonneg (x - 1 / 2)], by nlinarith [sq_nonneg (x - 1 / 2)]⟩
  · intro x₁ y₁ x₂ y₂ hx1 hx2 hy1 hy2 hz1 hz2 hw1 hw2
    nlinarith [sq_nonneg (x₁ - x₂ - 1), sq_nonneg (x₁ - x₂ + 1),
      sq_nonneg (y₁ - y₂ - 1), sq_nonneg (y₁ - y₂ + 1)]

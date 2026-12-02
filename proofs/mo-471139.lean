import OMAStatements.S_mo_471139
import Mathlib

-- Problem: Kurkov's block recursion for shifted excedance-set counts (MathOverflow 471139)
-- Disproof: without q < 2^m the identity fails. Take m = 0, q = 1, s = g = 1, t = 0:
-- the left side is countExcedance 3 = 1, the right side is 2 * 3 + 1 = 7.

open OMA.S_mo_471139

theorem OMA.P471139.ce1 : countExcedance 1 = 1 := by decide +kernel
theorem OMA.P471139.ce2 : countExcedance 2 = 3 := by decide +kernel
theorem OMA.P471139.ce3 : countExcedance 3 = 1 := by decide +kernel
theorem OMA.P471139.w110 : weight 1 1 0 = 1 := by decide +kernel
theorem OMA.P471139.w111 : weight 1 1 1 = 0 := by decide +kernel
theorem OMA.P471139.w200 : weight 2 0 0 = 1 := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471139.main) := by
  intro h
  have key := h 0 1 1 1 0 (by norm_num) (by norm_num)
  have hb : block 1 1 0 = 2 := by decide +kernel
  have hb0 : block 0 0 0 = 0 := by decide +kernel
  have hb1 : block 1 0 0 = 1 := by decide +kernel
  simp only [proposal, rowSum, coefficient, shifted, hb, hb0, hb1, Finset.sum_range_succ,
    Finset.sum_range_zero] at key
  norm_num [OMA.P471139.ce1, OMA.P471139.ce2, OMA.P471139.ce3, OMA.P471139.w110,
    OMA.P471139.w111, OMA.P471139.w200] at key

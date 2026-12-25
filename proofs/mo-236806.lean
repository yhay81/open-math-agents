import OMAStatements.S_mo_236806
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_236806.main := by
  intro N
  have hprod : ∀ (K : Type) [Field K] [CharZero K] (z : K),
      ∏ t ∈ Finset.Icc 1 N, (1 / (2 - z ^ t)) =
        1 / (2 ^ (1 + N) * ∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : K) * z ^ j)) := by
    intro K _ _ z
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.prod_insert (by simp)]
      rw [show 1 + (N + 1) = (1 + N) + 1 by omega]
      rw [Finset.prod_range_succ, pow_succ (2 : K) (1 + N)]
      rw [ih]
      have h2 : (2 : K) - z ^ (N + 1) = 2 * (1 - (1 / 2 : K) * z ^ (N + 1)) := by ring
      rw [h2, show 1 + N = N + 1 by omega]
      field_simp
  refine ⟨fun z => hprod ℂ z, fun k => ?_⟩
  have hfun : (fun z : ℝ => ∏ t ∈ Finset.Icc 1 N, (1 / (2 - z ^ t))) =
      (fun z : ℝ => 1 / (2 ^ (1 + N) * ∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : ℝ) * z ^ j))) :=
    funext (fun z => hprod ℝ z)
  rw [hfun]

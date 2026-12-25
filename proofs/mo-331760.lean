import OMAStatements.S_mo_331760
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_331760.main := by
  refine ⟨fun x => 2 * x, fun x => if (1 / 2 : ℝ) < x then 2 * x else 2 * x - 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨by linarith [hx.1], by ring⟩
  · intro x hx
    simp only [if_pos hx.1]
    exact ⟨by linarith [hx.1], by ring, by nlinarith [hx.1, hx.2], trivial⟩
  · intro x hx
    simp only [if_neg (not_lt_of_gt hx.2)]
    exact ⟨by linarith [hx.2], by ring, by nlinarith [hx.1, hx.2], by linarith⟩
  · exact Set.Ioo_infinite (by norm_num)
  · intro x hx y hy hxy
    dsimp only at hxy
    nlinarith [hx.1, hy.1]

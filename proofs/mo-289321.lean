import OMAStatements.S_mo_289321
import Mathlib.Tactic.Ring

open OMA.S_mo_289321

theorem OMA.solution : type_of% @OMA.S_mo_289321.main := by
  intro R _ a_F α₁ α₂
  refine ⟨?_, ?_, ?_⟩
  · simp only [normFormDisc, coeffMatrix, Matrix.det_fin_two_of]
    ring
  · simp only [normFormDisc, coeffMatrix, Matrix.det_fin_two_of]
    ring
  · intro g hg
    simp only [normFormDisc, Matrix.det_mul, hg, mul_one]

import OMAStatements.S_mo_46039
import Mathlib

open OMA.S_mo_46039 in
theorem OMA.solution : type_of% @OMA.S_mo_46039.main := by
  refine ⟨?_, ?_, by decide⟩
  · have h4 : (4 * (-1 : ZMod 5) ^ 3 + 27 * 0 ^ 2 : ZMod 5) = 1 := by decide
    have hinv : (1 : ZMod 5)⁻¹ = 1 := by
      haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
      simp
    rw [h4, hinv, mul_one]
    decide
  intro p hp
  dsimp only [onE, iMap] at hp ⊢
  have h5 : (5 : ZMod 5) = 0 := by decide
  exact ⟨by
      have hsq : (2 * p.2) ^ 2 = -p.2 ^ 2 := by linear_combination p.2 ^ 2 * h5
      rw [hsq, hp]; ring,
    Prod.ext (neg_neg p.1) (by
      change 2 * (2 * p.2) = -p.2
      linear_combination p.2 * h5)⟩

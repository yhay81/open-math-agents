import OMAStatements.S_mo_237041
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_237041.main := by
  intro n m t
  let M : Matrix (Fin n) (Fin m) ℚ := fun i j => t ^ (i.val + j.val)
  have hfact : M = Matrix.vecMulVec (fun i : Fin n => t ^ i.val) (fun j : Fin m => t ^ j.val) := by
    ext i j; simp [M, Matrix.vecMulVec_apply, pow_add]
  change M.rank ≤ 1
  rw [hfact]
  exact Matrix.rank_vecMulVec_le _ _

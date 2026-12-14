import OMAStatements.S_mo_119320
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_119320.main := by
  refine ⟨{
    toFun := fun q => !![q.re + q.imI, q.imJ + q.imK; q.imJ - q.imK, q.re - q.imI]
    invFun := fun M =>
      ⟨(M 0 0 + M 1 1) / 2, (M 0 0 - M 1 1) / 2, (M 0 1 + M 1 0) / 2, (M 0 1 - M 1 0) / 2⟩
    left_inv := fun q => by
      ext <;> dsimp <;> ring
    right_inv := fun M => by
      ext i j
      fin_cases i <;> fin_cases j <;> dsimp <;> ring
    map_mul' := fun x y => by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    map_add' := fun x y => by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    commutes' := fun r => by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
  }⟩

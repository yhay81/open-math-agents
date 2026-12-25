import OMAStatements.S_mo_214794
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_214794.main := by
  intro R _ g
  dsimp only
  let I : Matrix (Fin g) (Fin g) R := 1
  let Z : Matrix (Fin g) (Fin g) R := 0
  let J : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R := Matrix.fromBlocks Z I (-I) Z
  have hskew : J.transpose = -J := by
    simp [J, I, Z, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
  have hJ2 : J * J = -1 := by
    simp [J, I, Z, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]
  refine ⟨hskew, hJ2, ?_, ?_⟩
  · refine ⟨{
      carrier := {M | M.val.transpose * J * M.val = J}
      one_mem' := by change (1 : Matrix _ _ R).transpose * J * 1 = J; simp
      mul_mem' := fun {A B} hA hB ↦ by
        change (A.val * B.val).transpose * J * (A.val * B.val) = J
        calc (A.val * B.val).transpose * J * (A.val * B.val)
            = B.val.transpose * (A.val.transpose * J * A.val) * B.val := by
              rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
          _ = B.val.transpose * J * B.val := by rw [hA]
          _ = J := hB
      inv_mem' := fun {A} hA ↦ by
        change A.inv.transpose * J * A.inv = J
        have h1 : A.inv.transpose * A.val.transpose = 1 := by
          rw [← Matrix.transpose_mul, A.val_inv, Matrix.transpose_one]
        calc A.inv.transpose * J * A.inv
            = A.inv.transpose * (A.val.transpose * J * A.val) * A.inv := by rw [hA]
          _ = (A.inv.transpose * A.val.transpose) * J * (A.val * A.inv) := by
              simp [Matrix.mul_assoc]
          _ = 1 * J * 1 := by rw [h1, A.val_inv]
          _ = J := by simp }, fun _ ↦ Iff.rfl⟩
  · intro M u v hM
    calc dotProduct (M.mulVec u) (J.mulVec (M.mulVec v))
        = dotProduct u (M.transpose.mulVec (J.mulVec (M.mulVec v))) := by
          rw [← Matrix.vecMul_transpose M u]
          exact (Matrix.dotProduct_mulVec u M.transpose (J.mulVec (M.mulVec v))).symm
      _ = dotProduct u ((M.transpose * J * M).mulVec v) := by
          simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct u (J.mulVec v) := by rw [hM]

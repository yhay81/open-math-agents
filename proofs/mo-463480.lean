import OMAStatements.S_mo_463480
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_463480.main := by
  intro A _ M N P _ _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m n => simp
    | add x y hx hy => simp [hx, hy]
  · exact ⟨TensorProduct.assoc A M N P, fun m n p ↦ TensorProduct.assoc_tmul m n p⟩
  · exact ⟨TensorProduct.lid A M, TensorProduct.rid A M,
      fun m ↦ one_smul A m, fun m ↦ one_smul A m⟩
  · intro m n
    simp [TensorProduct.assoc_tmul, one_smul]

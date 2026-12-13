import OMAStatements.S_mo_315407
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

open OMA.S_mo_315407

theorem OMA.solution : type_of% @OMA.S_mo_315407.main := by
  intro k _
  refine ⟨fun {M A _ _ _ _} => (SymmetricAlgebra.lift (R := k) (M := M) (A := A)).symm, ?_, ?_⟩
  · intro M A B _ _ _ _ _ _ f ψ
    ext m
    rfl
  · intro M M' A _ _ _ _ _ _ f g
    ext m
    change f (symMap g (SymmetricAlgebra.ι k M' m)) = f (SymmetricAlgebra.ι k M (g m))
    simp [symMap]

import OMAStatements.S_mo_241665
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Int.Basic

open OMA.S_mo_241665

theorem OMA.solution : type_of% @OMA.S_mo_241665.main := by
  intro M _ _ _
  have : Module.Free ℤ M := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ M
  have : Fintype (Module.Free.ChooseBasisIndex ℤ M) := Fintype.ofFinite _
  refine ⟨Fintype.card (Module.Free.ChooseBasisIndex ℤ M), ⟨?_⟩⟩
  exact (b.equivFun.trans (LinearEquiv.funCongrLeft ℤ ℤ (Fintype.equivFin _).symm)).toAddEquiv

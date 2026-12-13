import OMAStatements.S_mo_476597
import Mathlib.Topology.Constructions

theorem OMA.solution : type_of% @OMA.S_mo_476597.main := by
  refine ⟨fun r i => r i i + 1, ?_, ?_⟩
  · refine continuous_pi fun i => ?_
    have h1 : Continuous (fun r : ℕ → ℕ → ℕ => r i i) :=
      (continuous_apply i).comp (continuous_apply i)
    exact continuous_of_discreteTopology.comp h1
  · intro r i heq
    have hi := congrFun heq i
    dsimp only at hi
    omega

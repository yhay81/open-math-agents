import OMAStatements.S_mo_511814
import Mathlib.Topology.ContinuousMap.Bounded.Star

open OMA.S_mo_511814

theorem OMA.solution : type_of% @OMA.S_mo_511814.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M N _ _ f g
    refine BoundedContinuousFunction.norm_le (norm_nonneg g) |>.mpr fun x => ?_
    exact BoundedContinuousFunction.norm_coe_le_norm g (f x)
  · intro M _
    ext g x
    rfl
  · intro L M N _ _ _ f₁ f₂
    ext g x
    rfl

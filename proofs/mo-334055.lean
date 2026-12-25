import OMAStatements.S_mo_334055
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_334055.main := by
  unfold OMA.S_mo_334055.L1 OMA.S_mo_334055.L2 OMA.S_mo_334055.cp4P1 OMA.S_mo_334055.cp4P2
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro k
    constructor
    · ring
    · push_cast; ring
  · intro a b hab
    dsimp only at hab
    omega
  · intro k hk heq
    nlinarith
  · intro k
    constructor
    · ring
    · push_cast; ring

import OMAStatements.S_mo_501678
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_501678.main := by
  intro K _ rk EX TX TM EY hframe
  have hnorm : EX + TX - TM = EY := by
    rw [hframe, add_sub_cancel_left]
  have hrk : rk TM = rk TX + rk EX - rk EY := by
    have h := congrArg rk hframe
    rw [map_add, map_add] at h
    omega
  refine ⟨hnorm, hrk, fun h ↦ by omega, fun h ↦ by omega, ?_⟩
  intro TM2 TY TM12 EZ hf2 hfp
  have hcomp : EX + TX = TM12 + EZ := by
    have h1 : EX + TX + TY = TM + (EY + TY) := by rw [hframe, add_assoc]
    rw [hf2, ← add_assoc, ← hfp] at h1
    have h2 : EX + TX + TY = TM12 + EZ + TY := by
      calc EX + TX + TY = TM12 + TY + EZ := h1
        _ = TM12 + EZ + TY := by rw [add_assoc, add_comm TY EZ, ← add_assoc]
    exact add_right_cancel h2
  have hrk12 : rk TM12 = rk TX + rk EX - rk EZ := by
    have h := congrArg rk hcomp
    rw [map_add, map_add] at h
    omega
  exact ⟨hcomp, hrk12⟩

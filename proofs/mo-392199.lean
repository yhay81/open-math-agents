import OMAStatements.S_mo_392199
import Mathlib

open OMA.S_mo_392199

theorem OMA.solution : type_of% @OMA.S_mo_392199.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, fun cA cB => ⟨by ring, rfl⟩⟩
  · intro α w L hpos
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have hx : 1 ≤ w x := hpos x (by simp)
      have hxs : xs.length ≤ (xs.map w).sum := ih (fun y hy => hpos y (by simp [hy]))
      omega
  · intro V T hT u v huv hreach
    have hb : T.IsBridge s(u, v) :=
      (SimpleGraph.isBridge_iff_forall_cycle_notMem huv).mpr fun _ p hp _ => hT.isAcyclic p hp
    exact hb hreach
  · intro V _ _ T _ hT
    exact hT.card_edgeFinset

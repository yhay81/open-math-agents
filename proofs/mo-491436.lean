import OMAStatements.S_mo_491436
import Mathlib

open OMA.S_mo_491436

theorem OMA.solution : type_of% @OMA.S_mo_491436.main := by
  intro A _ d hdd
  refine ⟨?_, ?_, ?_⟩
  · intro x; funext n
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => exact map_zero d
      | succ n => exact hdd (x n)
  · intro x; constructor
    · intro h n
      exact congrFun h (n + 1)
    · intro h; funext n
      cases n with
      | zero => rfl
      | succ n => exact h n
  · intro x y; constructor
    · rintro ⟨z, hz⟩
      exact ⟨sub_eq_zero.mp (congrFun hz 0), fun n => ⟨z n, congrFun hz (n + 1)⟩⟩
    · rintro ⟨h0, hs⟩
      choose z hz using hs
      refine ⟨z, funext fun n => ?_⟩
      cases n with
      | zero => exact sub_eq_zero.mpr h0
      | succ n => exact hz n

import OMAStatements.S_mo_59775
import Mathlib.Data.Set.Basic

theorem OMA.solution : type_of% @OMA.S_mo_59775.main := by
  constructor
  · intro S
    classical
    refine ⟨fun n => decide (n ∈ S), fun n _ => decide (n ∈ S), fun _ _ => rfl, ?_⟩
    intro n _
    exact decide_eq_true_iff
  · intro f e
    refine ⟨e, ?_⟩
    cases h : f e e <;> simp

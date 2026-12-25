import OMAStatements.S_mo_187699
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_187699.main := by
  intro p hp
  refine ⟨fun d hd => hp.eq_one_or_self_of_dvd d hd, fun a b => ?_⟩
  constructor
  · intro hab
    cases b with
    | zero =>
        left
        exact ⟨by simpa using hab, rfl⟩
    | succ b =>
        cases b with
        | zero =>
            right
            have : a = 0 := by omega
            exact ⟨this, rfl⟩
        | succ b =>
            have h2 : 2 ≤ p := hp.two_le
            nlinarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

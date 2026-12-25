import OMAStatements.S_mo_193485
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_193485.main := by
  constructor
  · rintro c r hr ⟨h0, h1⟩
    rw [abs_lt] at h0 h1
    linarith
  · intro r hr
    exact ⟨0, 1, by simpa, by simpa⟩

import OMAStatements.S_mo_23946
import Mathlib

/-!
A direct application of the corresponding Mathlib theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_23946.main := by
  intro x
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by have := Real.pi_pos; field_simp at hn; nlinarith⟩
  · rintro ⟨n, rfl⟩; exact ⟨n, by ring⟩

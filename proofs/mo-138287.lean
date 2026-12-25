import OMAStatements.S_mo_138287
import Mathlib

open OMA.S_mo_138287

theorem OMA.solution : type_of% @OMA.S_mo_138287.main := by
  intro a b u v w huv hvw
  have h1 : 2 * a + b ≤ max (2 * a + b) (a + 2 * b) := le_max_left _ _
  have h2 : a + 2 * b ≤ max (2 * a + b) (a + 2 * b) := le_max_right _ _
  cases u <;> cases v <;> cases w
  · exact absurd rfl huv
  · exact absurd rfl huv
  · simp only [weight, Bool.false_eq_true, ↓reduceIte]; linarith
  · exact absurd rfl hvw
  · exact absurd rfl hvw
  · simp only [weight, Bool.false_eq_true, ↓reduceIte]; linarith
  · exact absurd rfl huv
  · exact absurd rfl huv

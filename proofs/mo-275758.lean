import OMAStatements.S_mo_275758
import Mathlib.RingTheory.Kaehler.Basic

theorem OMA.solution : type_of% @OMA.S_mo_275758.main := by
  intro R S M _ _ _ _ _ _ _
  exact ⟨KaehlerDifferential.linearMapEquivDerivation R S, fun _ => rfl⟩

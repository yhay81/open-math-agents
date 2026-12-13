import OMAStatements.S_mo_310752
import Mathlib

open CategoryTheory CategoryTheory.Limits OMA.S_mo_310752

theorem OMA.solution : type_of% @OMA.S_mo_310752.main := by
  intro C _ J _ _ T _
  have hhas : HasColimitsOfShape J (Monad.Algebra T) :=
    ⟨fun D => Monad.forget_creates_colimits_of_monad_preserves D⟩
  have hpres : PreservesColimitsOfShape J (Monad.forget T) :=
    ⟨fun {D} => preservesColimit_of_createsColimit_and_hasColimit D (Monad.forget T)⟩
  exact ⟨hhas, hpres⟩

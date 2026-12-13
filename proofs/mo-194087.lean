import OMAStatements.S_mo_194087
import Mathlib

open OMA.S_mo_194087

namespace OMA_Helpers

private lemma complete_anti {I : Type} {κ₁ κ₂ : Cardinal.{0}} (hle : κ₁ ≤ κ₂)
    {F : Filter I} (hF : IsKappaComplete κ₂ F) : IsKappaComplete κ₁ F :=
  fun J hJ S hS => hF J (lt_of_lt_of_le hJ hle) S hS

private lemma aleph0_complete {I : Type} (F : Filter I) :
    IsKappaComplete Cardinal.aleph0 F := by
  intro J hJ S hS
  have hfin : Finite J := Cardinal.lt_aleph0_iff_finite.mp hJ
  exact Filter.iInter_mem.mpr hS

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_194087.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro δ κ κ' hle hSC I F hne hcomp
    exact hSC I F hne (OMA_Helpers.complete_anti hle hcomp)
  · intro δ' δ κ hle hSC I F hne hcomp
    obtain ⟨U, hUF, hUcomp⟩ := hSC I F hne hcomp
    exact ⟨U, hUF, OMA_Helpers.complete_anti hle hUcomp⟩
  · intro κ I F hne _
    exact ⟨Ultrafilter.of F, Ultrafilter.of_le F, OMA_Helpers.aleph0_complete _⟩

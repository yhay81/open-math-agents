import OMAStatements.S_mo_507839
import Mathlib

open OMA.S_mo_507839

theorem OMA.solution : type_of% @OMA.S_mo_507839.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨c0, c1, c2⟩ hchi hrib
    simp only [morseChi, isRibbon] at hchi hrib
    dsimp only at hchi hrib ⊢
    omega
  · refine ⟨rfl, ?_, ?_⟩
    · rintro ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩ ha hb
      simp only [isRibbon, stack] at ha hb ⊢
      omega
    · rintro ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩
      simp only [stack, Prod.mk.injEq]
      omega
  · intro k ⟨c0, c1, c2⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hrib
      simp only [isRibbon, satProfile, stack] at hrib ⊢
      simp [hrib]
    · simp only [morseChi, satProfile, stack]
      push_cast
      ring
    · intro hchi
      simp only [morseChi, satProfile, stack] at hchi ⊢
      push_cast
      nlinarith
  · intro α R g hrefl htrans hanti hmono
    refine ⟨hrefl, htrans, fun a b hab hba => ?_⟩
    exact hanti a b hab hba (le_antisymm (hmono a b hab) (hmono b a hba))

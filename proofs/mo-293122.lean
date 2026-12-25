import OMAStatements.S_mo_293122
import Mathlib

open OMA.S_mo_293122

theorem OMA.solution : type_of% @OMA.S_mo_293122.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, ?_⟩
    intro chiW chiY chiY' h1 h2
    rw [h1, h2]; ring
  · intro G _ H₁ H₂ hsup h1 h2 g
    have hbot1 : H₁ = ⊥ := eq_bot_iff.mpr fun x hx => Subgroup.mem_bot.mpr (h1 x hx)
    have hbot2 : H₂ = ⊥ := eq_bot_iff.mpr fun x hx => Subgroup.mem_bot.mpr (h2 x hx)
    rw [hbot1, hbot2, bot_sup_eq] at hsup
    have hg : g ∈ (⊥ : Subgroup G) := by rw [hsup]; trivial
    exact Subgroup.mem_bot.mp hg
  · intro M R
    refine ⟨Relation.EqvGen.is_equivalence R, fun x y hxy => ?_⟩
    have hr := Relation.EqvGen.rel x y hxy
    exact ⟨hr, Relation.EqvGen.symm _ _ hr, Relation.EqvGen.refl x⟩
  · intro chiW chiY h1 h2
    subst h1; subst h2
    exact ⟨by ring, by ring⟩

import OMAStatements.S_mo_384345
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_384345.main := by
  intro Z _ _ rat alg hom num h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · intro hrh hhn
    have hra : rat = alg := le_antisymm h1 (by rwa [hrh])
    have hah : alg = hom := le_antisymm h2 (by rwa [← hrh])
    have hrn : rat = num := hrh.trans hhn
    exact ⟨hra, hah, hhn, ⟨Submodule.quotEquivOfEq rat num hrn⟩⟩
  · intro _
    have hdim_le : ∀ {A B : Submodule ℚ Z}, A ≤ B →
        Module.finrank ℚ (Z ⧸ B) ≤ Module.finrank ℚ (Z ⧸ A) := by
      intro A B hab
      have ha := Submodule.finrank_quotient_add_finrank A
      have hb := Submodule.finrank_quotient_add_finrank B
      have hsub := Submodule.finrank_mono hab
      omega
    refine ⟨hdim_le h3, hdim_le h2, hdim_le h1, ?_⟩
    constructor
    · intro h; rw [h]
    · intro hdim
      have ha := Submodule.finrank_quotient_add_finrank rat
      have hb := Submodule.finrank_quotient_add_finrank hom
      have hfeq : Module.finrank ℚ rat = Module.finrank ℚ hom := by omega
      exact Submodule.eq_of_le_of_finrank_eq (h1.trans h2) hfeq
  · intro Z₂ _ _ rat₂ hom₂ f _ hmap hle
    refine ⟨Submodule.mapQ hom rat₂ f (fun x hx ↦ hle (hmap x hx)), fun x ↦ ?_⟩
    exact Submodule.mapQ_apply _ _ _ _

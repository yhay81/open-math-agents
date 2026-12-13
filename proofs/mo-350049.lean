import OMAStatements.S_mo_350049
import Mathlib.FieldTheory.Finite.GaloisField

theorem OMA.solution : type_of% @OMA.S_mo_350049.main := by
  intro F₁ F₂ _ _ _ _
  classical
  constructor
  · rintro ⟨e⟩
    have hcard_units : Fintype.card F₁ˣ = Fintype.card F₂ˣ := Fintype.card_congr e.toEquiv
    have hcard : Fintype.card F₁ = Fintype.card F₂ := by
      have h1 := Fintype.card_units (α := F₁)
      have h2 := Fintype.card_units (α := F₂)
      have hp1 : 0 < Fintype.card F₁ := Fintype.card_pos
      have hp2 : 0 < Fintype.card F₂ := Fintype.card_pos
      omega
    exact ⟨FiniteField.ringEquivOfCardEq hcard⟩
  · rintro ⟨e⟩
    exact ⟨Units.mapEquiv e.toMulEquiv⟩

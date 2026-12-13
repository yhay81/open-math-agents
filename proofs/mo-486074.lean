import OMAStatements.S_mo_486074

open CategoryTheory MonoidalCategory BraidedCategory

theorem OMA.solution : type_of% @OMA.S_mo_486074.main := by
  intro C _ _
  constructor
  · intro s₁ s₂ h
    cases s₁
    cases s₂
    cases h
    rfl
  · intro b
    constructor
    · rintro ⟨s, rfl⟩ X Y
      exact s.symmetry X Y
    · intro h
      exact ⟨{ toBraidedCategory := b, symmetry := h }, rfl⟩

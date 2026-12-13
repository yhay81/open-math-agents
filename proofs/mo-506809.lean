import OMAStatements.S_mo_506809

open OMA.S_mo_506809

theorem OMA.solution : type_of% @OMA.S_mo_506809.main := by
  intro R _ _ _ _ A B C hAB hBC ⟨E, hE1, hE2, hE3, hE4⟩
  let incl : B →ₗ[ℂ] C :=
    { toFun := fun b => ⟨b.1, hBC b.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨E.comp incl, ?_, ?_, ?_, ?_⟩
  · intro a
    exact hE1 a
  · intro a₁ a₂ b
    exact hE2 a₁ a₂ ⟨b.1, hBC b.2⟩
  · intro b
    exact hE3 ⟨b.1, hBC b.2⟩
  · intro b
    exact hE4 ⟨b.1, hBC b.2⟩

import OMAStatements.S_mo_158406

open OMA.S_mo_158406

theorem OMA.solution : type_of% @OMA.S_mo_158406.main := by
  intro X Y _ _ hX hY e
  have hcont : Continuous e := by
    rw [continuous_iff_isClosed]
    intro s hs
    rw [hX]
    rcases (hY s).mp hs with rfl | hfin
    · exact Or.inl Set.preimage_univ
    · exact Or.inr (hfin.preimage e.injective.injOn)
  have hcont_symm : Continuous e.symm := by
    rw [continuous_iff_isClosed]
    intro s hs
    rw [hY]
    rcases (hX s).mp hs with rfl | hfin
    · exact Or.inl Set.preimage_univ
    · exact Or.inr (hfin.preimage e.symm.injective.injOn)
  exact ⟨⟨e, hcont, hcont_symm⟩, rfl⟩

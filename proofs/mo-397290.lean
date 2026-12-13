import OMAStatements.S_mo_397290

open OMA.S_mo_397290

theorem OMA.solution : type_of% @OMA.S_mo_397290.main := by
  constructor
  · intro X I U s t hts hs
    rcases hs with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [Set.mem_iInter₂] at hx ⊢
    intro i hi
    exact hx i (hts hi)
  · intro X I J _ U V r href s hs
    rcases hs with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [Set.mem_iInter₂] at hx ⊢
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    exact href j (hx j hj)

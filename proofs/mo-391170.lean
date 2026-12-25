import OMAStatements.S_mo_391170

theorem OMA.solution : type_of% @OMA.S_mo_391170.main := by
  intro X Y _ _ S f Z1 Z2 W
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro hnd
      exact ⟨closure S, isClosed_closure, subset_closure, by
        intro h
        exact hnd (dense_iff_closure_eq.mpr h)⟩
    · rintro ⟨Z, hZc, hSZ, hZu⟩ hd
      have h1 : closure S ⊆ Z := closure_minimal hSZ hZc
      rw [dense_iff_closure_eq.mp hd] at h1
      exact hZu (Set.univ_subset_iff.mp h1)
  · intro hnd
    exact ⟨isClosed_closure, subset_closure,
      fun h => hnd (dense_iff_closure_eq.mpr h),
      fun _ hZc hSZ => closure_minimal hSZ hZc⟩
  · intro hIrr hZ1 hZ2 h1 h2 hu
    have h := (IrreducibleSpace.isIrreducible_univ (X := X)).2 (Z1ᶜ) (Z2ᶜ)
      hZ1.isOpen_compl hZ2.isOpen_compl
      (by rwa [Set.univ_inter, Set.nonempty_iff_ne_empty, ne_eq, Set.compl_empty_iff])
      (by rwa [Set.univ_inter, Set.nonempty_iff_ne_empty, ne_eq, Set.compl_empty_iff])
    obtain ⟨x, -, hx1, hx2⟩ := h
    have hx : x ∈ Z1 ∪ Z2 := by rw [hu]; trivial
    exact hx.elim hx1 hx2
  · intro hcont hsurj hWc hWu hsub
    refine ⟨hWc.preimage hcont, fun x hx => hsub ⟨x, hx, rfl⟩, ?_⟩
    intro h
    apply hWu
    ext y
    constructor
    · intro _; trivial
    · intro _
      obtain ⟨x, rfl⟩ := hsurj y
      have hx : x ∈ f ⁻¹' W := by rw [h]; trivial
      exact hx

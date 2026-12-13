import OMAStatements.S_mo_41809

open Set

theorem OMA.solution : type_of% @OMA.S_mo_41809.main := by
  intro X S _ _ _ fbar hfbar Z hZ_closed hZ_open
  have hclopen : IsClopen (fbar '' Z) := by
    refine ⟨hfbar.isClosedMap Z hZ_closed, ?_⟩
    have hEq : fbar '' Z = (Z.domRestrict fbar) '' univ := by
      ext s
      simp
    rw [hEq]
    exact hZ_open univ isOpen_univ
  have hdich : Z = ∅ ∨ fbar '' Z = univ := by
    rcases isClopen_iff.mp hclopen with hemp | huniv
    · left
      exact image_eq_empty.mp hemp
    · right
      exact huniv
  refine ⟨hdich, ?_⟩
  intro _ hnot_proper s₀ hcomp hdense
  rcases hdich with rfl | hsurj
  · apply hnot_proper
    have hEq : (∅ᶜ : Set X).domRestrict fbar = fbar ∘ Subtype.val := rfl
    rw [hEq]
    have hsub : IsProperMap (Subtype.val : (∅ᶜ : Set X) → X) :=
      (isClosed_compl_iff.mpr isOpen_empty).isClosedEmbedding_subtypeVal.isProperMap
    exact hfbar.comp hsub
  · have hs₀ : s₀ ∈ fbar '' Z := hsurj.symm ▸ mem_univ s₀
    obtain ⟨z, hzZ, hfz⟩ := hs₀
    have hz_fiber : z ∈ fbar ⁻¹' {s₀} := hfz
    have hz_cl : z ∈ closure (Zᶜ ∩ fbar ⁻¹' {s₀}) := hdense hz_fiber
    rw [hcomp.isClosed.closure_eq] at hz_cl
    exact hz_cl.1 hzZ

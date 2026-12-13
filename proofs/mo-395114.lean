import OMAStatements.S_mo_395114

/-!
Proof for MathOverflow 395114: sets with the Baire property contain all open sets and are
closed under complements and countable unions.
Credit: @yhay81
-/

namespace OMA.P_mo_395114

private lemma hasBaireProperty_of_isClosed {X : Type} [TopologicalSpace X]
    {F : Set X} (hF : IsClosed F) : OMA.S_mo_395114.HasBaireProperty F := by
  refine ⟨interior F, isOpen_interior, ?_⟩
  have hsub : Fᶜ ∪ interior F ⊆ (symmDiff F (interior F))ᶜ := by
    intro x hx hmem
    rcases hx with hxc | hxi
    · rcases hmem with ⟨hxF, _⟩ | ⟨hxi, _⟩
      · exact hxc hxF
      · exact hxc (interior_subset hxi)
    · rcases hmem with ⟨_, hxni⟩ | ⟨_, hxnF⟩
      · exact hxni hxi
      · exact hxnF (interior_subset hxi)
  have hopen : IsOpen (Fᶜ ∪ interior F) := hF.isOpen_compl.union isOpen_interior
  have hdense : Dense (Fᶜ ∪ interior F) := by
    rw [dense_iff_inter_open]
    intro V hV hVne
    by_cases hVF : V ⊆ F
    · obtain ⟨y, hy⟩ := hVne
      exact ⟨y, hy, Or.inr (interior_maximal hVF hV hy)⟩
    · rw [Set.not_subset] at hVF
      obtain ⟨y, hyV, hyF⟩ := hVF
      exact ⟨y, hyV, Or.inl hyF⟩
  exact Filter.mem_of_superset (residual_of_dense_Gδ hopen.isGδ hdense) hsub

end OMA.P_mo_395114

open OMA.S_mo_395114 OMA.P_mo_395114 in
theorem OMA.solution : type_of% @OMA.S_mo_395114.main := by
  intro X _
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    refine ⟨U, hU, ?_⟩
    simp only [symmDiff_self, Set.bot_eq_empty, Set.compl_empty]
    exact Filter.univ_mem
  · intro A ⟨U, hU, hAU⟩
    obtain ⟨V, hV, hUV⟩ := hasBaireProperty_of_isClosed hU.isClosed_compl
    refine ⟨V, hV, ?_⟩
    refine Filter.mem_of_superset (Filter.inter_mem hAU hUV) ?_
    intro x ⟨hx1, hx2⟩ hxAV
    rcases hxAV with ⟨hxAc, hxVn⟩ | ⟨hxV, hxAnc⟩
    · by_cases hxU : x ∈ U
      · exact hx1 (Or.inr ⟨hxU, hxAc⟩)
      · exact hx2 (Or.inl ⟨hxU, hxVn⟩)
    · by_cases hxU : x ∈ U
      · exact hx2 (Or.inr ⟨hxV, fun h => h hxU⟩)
      · exact hx1 (Or.inl ⟨not_not.mp hxAnc, hxU⟩)
  · intro A hA
    choose U hU hAU using hA
    refine ⟨⋃ n, U n, isOpen_iUnion hU, ?_⟩
    refine Filter.mem_of_superset (countable_iInter_mem.mpr hAU) ?_
    intro x hx hmem
    rw [Set.mem_iInter] at hx
    rcases hmem with ⟨hxA, hxUn⟩ | ⟨hxU, hxAn⟩
    · rw [Set.mem_iUnion] at hxA
      obtain ⟨n, hxn⟩ := hxA
      have hxnU : x ∉ U n := fun h => hxUn (Set.mem_iUnion.mpr ⟨n, h⟩)
      exact hx n (Or.inl ⟨hxn, hxnU⟩)
    · rw [Set.mem_iUnion] at hxU
      obtain ⟨n, hxn⟩ := hxU
      have hxnA : x ∉ A n := fun h => hxAn (Set.mem_iUnion.mpr ⟨n, h⟩)
      exact hx n (Or.inr ⟨hxn, hxnA⟩)

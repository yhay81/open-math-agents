import OMAStatements.S_mo_116956

open CategoryTheory TopologicalSpace

namespace OMA_Helpers_mo_116956

private lemma numerable_pullback {X : Type} [TopologicalSpace X]
    {U W : Opens X} (h : W ⟶ U) {R : Presieve U} (hR : OMA.S_mo_116956.IsNumerablePresieve R) :
    ∃ T : Presieve W, OMA.S_mo_116956.IsNumerablePresieve T ∧ T.FactorsThruAlong R h := by
  rcases hR with ⟨ι, f, hf⟩
  let incl : C(W, U) := ⟨fun x => ⟨x.1, h.le x.2⟩, continuous_subtype_val.subtype_mk _⟩
  let T : Presieve W := fun Z _ => ∃ (V : Opens X) (g : V ⟶ U), R g ∧ Z = V ⊓ W
  refine ⟨T, ?_, ?_⟩
  · refine ⟨ι, ⟨fun i => (f i).comp incl, ?_, fun i x => f.nonneg i (incl x),
      fun x _ => f.sum_eq_one (Set.mem_univ (incl x)), fun x => f.sum_le_one (incl x)⟩, ?_⟩
    · intro x
      rcases f.locallyFinite (incl x) with ⟨s, hs, hfin⟩
      refine ⟨incl ⁻¹' s, incl.continuous.continuousAt.preimage_mem_nhds hs, ?_⟩
      refine hfin.subset fun i hi => ?_
      rcases hi with ⟨y, hy1, hy2⟩
      exact ⟨incl y, hy1, hy2⟩
    · intro i
      rcases hf i with ⟨V, g, hg, hsub⟩
      refine ⟨V ⊓ W, homOfLE inf_le_right, ⟨V, g, hg, rfl⟩, ?_⟩
      intro x hx
      have hmem : incl x ∈ tsupport (f i) :=
        tsupport_comp_subset_preimage (f i) incl.continuous hx
      exact ⟨hsub hmem, x.2⟩
  · intro Z e he
    rcases he with ⟨V, g, hg, rfl⟩
    exact ⟨V, homOfLE inf_le_left, g, hg, Subsingleton.elim _ _⟩

end OMA_Helpers_mo_116956

theorem OMA.solution : type_of% @OMA.S_mo_116956.main := by
  intro X _
  let K : Coverage (Opens X) :=
    { coverings := fun U => {R : Presieve U | OMA.S_mo_116956.IsNumerablePresieve R}
      pullback := fun _ _ h _ hR => OMA_Helpers_mo_116956.numerable_pullback h hR }
  have hle : K.toGrothendieck ≤ Opens.grothendieckTopology X := by
    rw [(Coverage.gi (C := Opens X)).gc.le_iff_le]
    intro U R hR
    rcases hR with ⟨ι, f, hf⟩
    intro x hx
    have hsum : ∑ᶠ i, f i ⟨x, hx⟩ = 1 := f.sum_eq_one (Set.mem_univ (⟨x, hx⟩ : U))
    have hex : ∃ i, f i ⟨x, hx⟩ ≠ 0 := by
      by_contra hall
      push Not at hall
      have : ∑ᶠ i, f i ⟨x, hx⟩ = 0 := by simp [hall]
      linarith
    rcases hex with ⟨i, hi⟩
    rcases hf i with ⟨V, g, hg, hsub⟩
    have hxV : x ∈ V := hsub (subset_tsupport (f i) hi)
    exact ⟨V, g, Sieve.le_generate R _ g hg, hxV⟩
  refine ⟨K, fun _ _ => Iff.rfl, hle, ?_⟩
  intro hT2 hPara
  apply le_antisymm hle
  intro U S hS
  have : T2Space X := hT2
  have : ParacompactSpace U := hPara U
  let ι := {V : Opens X // ∃ g : V ⟶ U, S g}
  let W : ι → Set U := fun i => {x : U | (x : X) ∈ i.1}
  have hWopen : ∀ i : ι, IsOpen (W i) := fun i => i.1.isOpen.preimage continuous_subtype_val
  have hWcov : (Set.univ : Set U) ⊆ ⋃ i : ι, W i := by
    intro x _
    rcases hS x.1 x.2 with ⟨V, g, hg, hxV⟩
    exact Set.mem_iUnion.2 ⟨⟨V, g, hg⟩, hxV⟩
  obtain ⟨f, hfsub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ W hWopen hWcov
  have hnum : OMA.S_mo_116956.IsNumerablePresieve S.arrows := by
    refine ⟨ι, f, fun i => ?_⟩
    rcases i.2 with ⟨g, hg⟩
    exact ⟨i.1, g, hg, hfsub i⟩
  exact K.mem_toGrothendieck_sieves_of_superset le_rfl hnum

import OMAStatements.S_mo_212249

open Set Filter Topology

namespace OMA_Helpers

section MappingSpaceHomeomorph

variable {G E X : Type} [Group G] [TopologicalSpace E] [LocallyCompactSpace E]
  [MulAction G E] [ContinuousConstSMul G E] [TopologicalSpace X]

private abbrev Q (G E : Type) [Group G] [MulAction G E] := MulAction.orbitRel.Quotient G E

private abbrev InvMap (G E X : Type) [Group G] [TopologicalSpace E] [MulAction G E]
    [TopologicalSpace X] :=
  {f : C(E, X) // ∀ (g : G) (e : E), f (g • e) = f e}

private def quotMap : C(E, Q G E) :=
  ⟨Quotient.mk (MulAction.orbitRel G E), MulAction.isOpenQuotientMap_quotientMk.continuous⟩

private def toInvMap (φ : C(Q G E, X)) : InvMap G E X :=
  ⟨φ.comp quotMap, fun g e => congrArg φ (Quotient.sound ⟨g, rfl⟩)⟩

private def fromInvMap (f : InvMap G E X) : C(Q G E, X) :=
  ⟨Quotient.lift f.1 (by rintro a b ⟨g, rfl⟩; exact f.2 g b), by
    rw [← (MulAction.isOpenQuotientMap_quotientMk (Γ := G) (T := E)).continuous_comp_iff]
    exact f.1.continuous⟩

omit [LocallyCompactSpace E] in
private lemma continuous_toInvMap : Continuous (toInvMap (G := G) (E := E) (X := X)) :=
  (ContinuousMap.continuous_precomp quotMap).subtype_mk _

private lemma continuous_fromInvMap : Continuous (fromInvMap (G := G) (E := E) (X := X)) := by
  rw [ContinuousMap.continuous_compactOpen]
  intro K hK U hU
  rw [isOpen_iff_mem_nhds]
  intro f₀ hf₀
  have hq_open : IsOpenMap (Quotient.mk (MulAction.orbitRel G E) : E → Q G E) :=
    MulAction.isOpenQuotientMap_quotientMk.isOpenMap
  have hcov : ∀ b : K, ∃ N : Set E,
      IsCompact N ∧ N ⊆ f₀.1 ⁻¹' U ∧ b.1 ∈ Quotient.mk (MulAction.orbitRel G E) '' interior N := by
    intro ⟨b, hb⟩
    obtain ⟨e, he⟩ := Quotient.mk_surjective b
    have hf₀e : e ∈ f₀.1 ⁻¹' U := by
      show f₀.1 e ∈ U
      have : fromInvMap f₀ b = f₀.1 e := by rw [← he]; rfl
      rw [← this]
      exact hf₀ hb
    have hnhds : f₀.1 ⁻¹' U ∈ 𝓝 e := (f₀.1.continuous.isOpen_preimage U hU).mem_nhds hf₀e
    obtain ⟨N, hN_nhds, hN_sub, hN_comp⟩ := LocallyCompactSpace.local_compact_nhds e _ hnhds
    refine ⟨N, hN_comp, hN_sub, e, mem_interior_iff_mem_nhds.mpr hN_nhds, he⟩
  choose N hN_comp hN_sub hb_mem using hcov
  have hK_sub : K ⊆ ⋃ b : K, Quotient.mk (MulAction.orbitRel G E) '' interior (N b) := by
    intro b hb
    exact mem_iUnion.mpr ⟨⟨b, hb⟩, hb_mem ⟨b, hb⟩⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun b : K => Quotient.mk (MulAction.orbitRel G E) '' interior (N b))
    (fun b => hq_open _ isOpen_interior) hK_sub
  let K' : Set E := ⋃ b ∈ s, N b
  have hK'_comp : IsCompact K' := s.isCompact_biUnion fun b _ => hN_comp b
  let W : Set (InvMap G E X) := Subtype.val ⁻¹' {g : C(E, X) | MapsTo g K' U}
  have hW_open : IsOpen W :=
    (ContinuousMap.isOpen_setOf_mapsTo hK'_comp hU).preimage continuous_subtype_val
  have hf₀W : f₀ ∈ W := by
    intro e he
    obtain ⟨b, _, heb⟩ := mem_iUnion₂.mp he
    exact hN_sub b heb
  have hW_sub : W ⊆ {f : InvMap G E X | MapsTo (fromInvMap f) K U} := by
    intro f hf b hb
    obtain ⟨b', hb's, hb'mem⟩ := mem_iUnion₂.mp (hs hb)
    obtain ⟨e, he_int, rfl⟩ := hb'mem
    have heK' : e ∈ K' := mem_biUnion hb's (interior_subset he_int)
    exact hf heK'
  exact Filter.mem_of_superset (hW_open.mem_nhds hf₀W) hW_sub

private def mapHomeomorph : C(Q G E, X) ≃ₜ InvMap G E X where
  toFun := toInvMap
  invFun := fromInvMap
  left_inv φ := by
    ext b
    induction b using Quotient.ind
    rfl
  right_inv f := by
    ext e
    rfl
  continuous_toFun := continuous_toInvMap
  continuous_invFun := continuous_fromInvMap

end MappingSpaceHomeomorph

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_212249.main := by
  intro G E X _ _ _ _ _ _
  exact ⟨mapHomeomorph⟩

import OMAStatements.S_mo_352462

-- Problem: Compact G-ENRs and Euler characteristic strata in X^K / NK (MathOverflow 352462)
-- Credit: @yhay81

namespace OMA.P352462

open OMA.S_mo_352462

private lemma isConj_refl {G : Type*} [Group G] (H : Subgroup G) : IsConjSubgroup H H :=
  ⟨1, fun a => by simp⟩

private lemma isConj_symm {G : Type*} [Group G] {H₁ H₂ : Subgroup G}
    (h : IsConjSubgroup H₁ H₂) : IsConjSubgroup H₂ H₁ := by
  rcases h with ⟨g, hg⟩
  refine ⟨g⁻¹, fun a => ?_⟩
  have := hg (g⁻¹ * a * g)
  have h1 : g * (g⁻¹ * a * g) * g⁻¹ = a := by simp [mul_assoc]
  rw [h1] at this
  simpa using this.symm

private lemma isConj_trans {G : Type*} [Group G] {H₁ H₂ H₃ : Subgroup G}
    (h12 : IsConjSubgroup H₁ H₂) (h23 : IsConjSubgroup H₂ H₃) : IsConjSubgroup H₁ H₃ := by
  rcases h12 with ⟨g₁, hg₁⟩
  rcases h23 with ⟨g₂, hg₂⟩
  refine ⟨g₂ * g₁, fun a => ?_⟩
  rw [hg₁ a, hg₂ (g₁ * a * g₁⁻¹)]
  simp [mul_assoc]

private lemma subConj_of_isConj {G : Type*} [Group G] {H₁ H₂ : Subgroup G}
    (h : IsConjSubgroup H₁ H₂) : SubConjSubgroup H₁ H₂ := by
  rcases h with ⟨g, hg⟩
  exact ⟨g, fun a ha => (hg a).mp ha⟩

private lemma subConj_trans {G : Type*} [Group G] {H₁ H₂ H₃ : Subgroup G}
    (h12 : SubConjSubgroup H₁ H₂) (h23 : SubConjSubgroup H₂ H₃) : SubConjSubgroup H₁ H₃ := by
  rcases h12 with ⟨g₁, hg₁⟩
  rcases h23 with ⟨g₂, hg₂⟩
  refine ⟨g₂ * g₁, fun a ha => ?_⟩
  have := hg₂ (g₁ * a * g₁⁻¹) (hg₁ a ha)
  simpa [mul_assoc] using this

private lemma stabilizer_isClosed {G X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] (x : X) :
    IsClosed (MulAction.stabilizer G x : Set G) := by
  have heq : (MulAction.stabilizer G x : Set G) = (fun g : G => g • x) ⁻¹' {x} := by
    ext g
    simp [MulAction.mem_stabilizer_iff]
  rw [heq]
  exact isClosed_singleton.preimage (continuous_id.smul continuous_const)

private lemma normalizer_isClosed {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K : Subgroup G) (hK : IsClosed (K : Set G)) :
    IsClosed (Subgroup.normalizer (K : Set G) : Set G) := by
  have heq : (Subgroup.normalizer (K : Set G) : Set G) =
      ⋂ k ∈ (K : Set G),
        ((fun g : G => g * k * g⁻¹) ⁻¹' (K : Set G)) ∩
        ((fun g : G => g⁻¹ * k * g) ⁻¹' (K : Set G)) := by
    ext g
    simp only [SetLike.mem_coe, Subgroup.mem_normalizer_iff, Set.mem_iInter, Set.mem_inter_iff,
      Set.mem_preimage]
    constructor
    · intro hg k hk
      refine ⟨(hg k).mp hk, ?_⟩
      have h1 := (hg (g⁻¹ * k * g)).mpr
      have h2 : g * (g⁻¹ * k * g) * g⁻¹ = k := by simp [mul_assoc]
      rw [h2] at h1
      exact h1 hk
    · intro hg h
      constructor
      · intro hh
        exact (hg h hh).1
      · intro hh
        have h2 := (hg (g * h * g⁻¹) hh).2
        have h3 : g⁻¹ * (g * h * g⁻¹) * g = h := by simp [mul_assoc]
        rw [h3] at h2
        exact h2
  rw [heq]
  refine isClosed_biInter fun k _ => ?_
  exact (hK.preimage ((continuous_id.mul continuous_const).mul continuous_inv)).inter
    (hK.preimage ((continuous_inv.mul continuous_const).mul continuous_id))

private lemma fixedSet_isClosed {G X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] (K : Subgroup G) :
    IsClosed (fixedSet (X := X) K) := by
  have heq : fixedSet (X := X) K = ⋂ k ∈ (K : Set G), {x : X | k • x = x} := by
    ext x
    simp [fixedSet]
  rw [heq]
  exact isClosed_biInter fun k _ => isClosed_eq (continuous_const.smul continuous_id) continuous_id

private lemma geStratum_isClosed {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]
    (K H : Subgroup G) :
    IsClosed (geStratum (X := X) K H) := by
  let A : Set X := (fun p : G × X => p.1 • p.2) '' (Set.univ ×ˢ fixedSet (X := X) H)
  have hA_compact : IsCompact A :=
    (isCompact_univ.prod (fixedSet_isClosed (X := X) H).isCompact).image continuous_smul
  have hA_closed : IsClosed A := hA_compact.isClosed
  have heq : geStratum (X := X) K H = Subtype.val ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨⟨g, g⁻¹ • (x : X)⟩, ⟨Set.mem_univ _, ?_⟩, by simp⟩
      intro h hh
      have hx : (g * h * g⁻¹) • (x : X) = (x : X) := hg h hh
      calc h • (g⁻¹ • (x : X))
          = (g⁻¹ * (g * h * g⁻¹)) • (x : X) := by
              rw [← mul_smul]; congr 1; simp [mul_assoc]
        _ = g⁻¹ • ((g * h * g⁻¹) • (x : X)) := by rw [mul_smul]
        _ = g⁻¹ • (x : X) := by rw [hx]
    · rintro ⟨⟨g, y⟩, ⟨_, hy⟩, hgy⟩
      refine ⟨g, fun h hh => ?_⟩
      change (g * h * g⁻¹) • (x : X) = (x : X)
      rw [← hgy]
      calc (g * h * g⁻¹) • (g • y)
          = (g * h * g⁻¹ * g) • y := by rw [← mul_smul]
        _ = (g * h) • y := by congr 1; simp [mul_assoc]
        _ = g • (h • y) := by rw [mul_smul]
        _ = g • y := by rw [hy h hh]
  rw [heq]
  exact hA_closed.preimage continuous_subtype_val

private lemma stabilizer_smul_conj {G X : Type*} [Group G] [MulAction G X] (g : G) (x : X) :
    IsConjSubgroup (MulAction.stabilizer G x) (MulAction.stabilizer G (g • x)) := by
  refine ⟨g, fun a => ?_⟩
  simp only [MulAction.mem_stabilizer_iff]
  constructor
  · intro ha
    calc (g * a * g⁻¹) • (g • x)
        = (g * a * g⁻¹ * g) • x := by rw [← mul_smul]
      _ = (g * a) • x := by congr 1; simp [mul_assoc]
      _ = g • (a • x) := by rw [mul_smul]
      _ = g • x := by rw [ha]
  · intro ha
    have h1 : g⁻¹ • ((g * a * g⁻¹) • (g • x)) = g⁻¹ • (g • x) := by rw [ha]
    have h2 : g⁻¹ • ((g * a * g⁻¹) • (g • x)) = a • x := by
      rw [← mul_smul, ← mul_smul]
      congr 1
      simp [mul_assoc]
    have h3 : g⁻¹ • (g • x) = x := by simp
    rw [h2, h3] at h1
    exact h1

end OMA.P352462

open OMA.S_mo_352462 OMA.P352462 in
theorem OMA.solution : type_of% @OMA.S_mo_352462.main := by
  intro G X _ _ _ _ _ _ _ _ _ K hK
  refine ⟨fun x => stabilizer_isClosed x, normalizer_isClosed K hK, ?_⟩
  intro S hS hAnti H
  let π : fixedSet (X := X) K →
      Quotient (MulAction.orbitRel (Subgroup.normalizer (K : Set G))
        (fixedSet (X := X) K)) :=
    Quotient.mk (MulAction.orbitRel (Subgroup.normalizer (K : Set G))
      (fixedSet (X := X) K))
  have : CompactSpace (fixedSet (X := X) K) :=
    isCompact_iff_compactSpace.mp (fixedSet_isClosed (X := X) K).isCompact
  have hge_closed : IsClosed (geStratum (X := X) K H) := geStratum_isClosed K H
  have hgt_eq : gtStratum (X := X) K H =
      ⋃ H' ∈ ((S : Set (Subgroup G)) ∩
        {H' | SubConjSubgroup H H' ∧ ¬ IsConjSubgroup H H'}),
        geStratum (X := X) K H' := by
    ext x
    simp only [gtStratum, Set.mem_sdiff, geStratum, eqStratum, Set.mem_ofPred_eq, Set.mem_iUnion,
      Set.mem_inter_iff, Finset.mem_coe]
    constructor
    · rintro ⟨hsub, hnotconj⟩
      rcases hS x with ⟨H', hH'S, hH'conj⟩
      refine ⟨H', ⟨hH'S, ?_, ?_⟩, subConj_of_isConj hH'conj⟩
      · exact subConj_trans hsub (subConj_of_isConj (isConj_symm hH'conj))
      · intro hHH'
        exact hnotconj (isConj_trans hHH' hH'conj)
    · rintro ⟨H', ⟨_, hHH', hnotHH'⟩, hH'x⟩
      refine ⟨subConj_trans hHH' hH'x, ?_⟩
      intro hHx
      have hH'H : SubConjSubgroup H' H :=
        subConj_trans hH'x (subConj_of_isConj (isConj_symm hHx))
      exact hnotHH' (hAnti H H' hHH' hH'H)
  have hgt_closed : IsClosed (gtStratum (X := X) K H) := by
    rw [hgt_eq]
    exact (S.finite_toSet.subset Set.inter_subset_left).isClosed_biUnion
      fun H' _ => geStratum_isClosed K H'
  have hsat_ge : π ⁻¹' (π '' geStratum (X := X) K H) = geStratum (X := X) K H := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hrel : MulAction.orbitRel (Subgroup.normalizer (K : Set G)) (fixedSet (X := X) K) y x :=
        Quotient.exact hyx
      rcases hrel with ⟨n, hn⟩
      have hconj := stabilizer_smul_conj (n : G) (x : X)
      have hval : (n : G) • (x : X) = (y : X) := congrArg Subtype.val hn
      rw [hval] at hconj
      exact subConj_trans hy (subConj_of_isConj (isConj_symm hconj))
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hsat_gt : π ⁻¹' (π '' gtStratum (X := X) K H) = gtStratum (X := X) K H := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨y, ⟨hy_ge, hy_neq⟩, hyx⟩
      have hrel : MulAction.orbitRel (Subgroup.normalizer (K : Set G)) (fixedSet (X := X) K) y x :=
        Quotient.exact hyx
      rcases hrel with ⟨n, hn⟩
      have hconj := stabilizer_smul_conj (n : G) (x : X)
      have hval : (n : G) • (x : X) = (y : X) := congrArg Subtype.val hn
      rw [hval] at hconj
      refine ⟨subConj_trans hy_ge (subConj_of_isConj (isConj_symm hconj)), ?_⟩
      intro hHx
      exact hy_neq (isConj_trans hHx hconj)
    · intro hx
      exact ⟨x, hx, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isClosed_coinduced.mpr (by change IsClosed (π ⁻¹' (π '' geStratum K H)); rw [hsat_ge]; exact hge_closed)
  · exact hge_closed.isCompact.image continuous_quot_mk
  · exact isClosed_coinduced.mpr (by change IsClosed (π ⁻¹' (π '' gtStratum K H)); rw [hsat_gt]; exact hgt_closed)
  · exact hgt_closed.isCompact.image continuous_quot_mk
  · exact Set.image_mono Set.sdiff_subset
  · ext q
    simp only [Set.mem_sdiff, Set.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hnot⟩
      refine ⟨x, ?_, rfl⟩
      by_contra hneq
      exact hnot ⟨x, ⟨hx, hneq⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, subConj_of_isConj hx, rfl⟩, ?_⟩
      rintro ⟨y, hy, hyx⟩
      have hx_in : x ∈ π ⁻¹' (π '' gtStratum (X := X) K H) := ⟨y, hy, hyx⟩
      rw [hsat_gt] at hx_in
      exact hx_in.2 hx

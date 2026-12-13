import OMAStatements.S_mo_230165

open scoped ContDiff Manifold Topology
open OMA.S_mo_230165

theorem OMA.solution : type_of% @OMA.S_mo_230165.main := by
  intro E _ _ M _ _ _ A ℱ f
  constructor
  · rintro ⟨F, ⟨hF, hFeq⟩, _⟩ i
    exact ⟨F, hF.contMDiffOn, fun a x _ => hFeq a x⟩
  · intro hloc
    let leafOf (p : M) : A := Classical.choose (ℱ.isPartition p)
    have hmem (p : M) : p ∈ ℱ.leaf (leafOf p) :=
      (Classical.choose_spec (ℱ.isPartition p)).1
    have huniq (p : M) (a : A) (ha : p ∈ ℱ.leaf a) : a = leafOf p :=
      (Classical.choose_spec (ℱ.isPartition p)).2 a ha
    let F : M → ℝ := fun p => f (leafOf p) ⟨p, hmem p⟩
    have hFeq : ∀ (a : A) (x : ℱ.leaf a), F x = f a x := by
      intro a ⟨p, hp⟩
      have ha : a = leafOf p := huniq p a hp
      subst ha
      rfl
    have hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ F := by
      intro p
      have hp_univ : p ∈ ⋃ i : ℱ.I, ℱ.U i := by
        rw [ℱ.cover_U]
        trivial
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp_univ
      obtain ⟨F_i, hFi_smooth, hFi_eq⟩ := hloc i
      have hcongr : Set.EqOn F F_i (ℱ.U i) := by
        intro q hq
        rw [hFeq (leafOf q) ⟨q, hmem q⟩, hFi_eq (leafOf q) ⟨q, hmem q⟩ hq]
      exact (hFi_smooth.congr hcongr).contMDiffAt ((ℱ.isOpen_U i).mem_nhds hi)
    refine ⟨F, ⟨hF, hFeq⟩, ?_⟩
    rintro G ⟨_, hGeq⟩
    funext p
    rw [hGeq (leafOf p) ⟨p, hmem p⟩, hFeq (leafOf p) ⟨p, hmem p⟩]

import OMAStatements.S_mo_37411
import Mathlib

namespace OMA.P_mo_37411

open OMA.S_mo_37411

private lemma infinite_univ_of_connected_t1 {X : Type*} [TopologicalSpace X] [T1Space X]
    [ConnectedSpace X] [Nontrivial X] : (Set.univ : Set X).Infinite := by
  intro hfin
  haveI : Finite X := Set.finite_univ_iff.mp hfin
  haveI : DiscreteTopology X := inferInstance
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hclopen : IsClopen ({x} : Set X) := ⟨isClosed_discrete _, isOpen_discrete _⟩
  rcases isClopen_iff.mp hclopen with hemp | huniv
  · exact Set.singleton_ne_empty x hemp
  · have hy : y ∈ ({x} : Set X) := by rw [huniv]; trivial
    exact hxy (Set.mem_singleton_iff.mp hy).symm

private lemma isConnected_insert_of_cut {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    {x₀ : X} {U V : Set X} (hUo : IsOpen U) (hVo : IsOpen V)
    (hdisj : Disjoint U V) (hcov : U ∪ V = ({x₀} : Set X)ᶜ) :
    IsConnected (insert x₀ U) := by
  refine ⟨⟨x₀, Set.mem_insert _ _⟩, ?_⟩
  intro W₁ W₂ hW₁ hW₂ hsub hne₁ hne₂
  by_contra hdisjW
  rw [Set.not_nonempty_iff_eq_empty] at hdisjW
  have hx0_mem : x₀ ∈ W₁ ∪ W₂ := hsub (Set.mem_insert _ _)
  have hmain : ∀ (A B : Set X), IsOpen A → IsOpen B →
      insert x₀ U ⊆ A ∪ B → (insert x₀ U ∩ A).Nonempty → (insert x₀ U ∩ B).Nonempty →
      insert x₀ U ∩ (A ∩ B) = ∅ → x₀ ∈ A → False := by
    intro A B hAo hBo hAB _ hneB hABe hxA
    have hxB : x₀ ∉ B := fun hxB => by
      have : x₀ ∈ insert x₀ U ∩ (A ∩ B) := ⟨Set.mem_insert _ _, hxA, hxB⟩
      rw [hABe] at this
      exact this
    let O₁ : Set X := A ∪ V
    let O₂ : Set X := B ∩ U
    have hO₁ : IsOpen O₁ := hAo.union hVo
    have hO₂ : IsOpen O₂ := hBo.inter hUo
    have hOcov : Set.univ ⊆ O₁ ∪ O₂ := by
      intro z _
      by_cases hzV : z ∈ V
      · exact Or.inl (Or.inr hzV)
      · have hzA : z ∈ insert x₀ U := by
          by_cases hzx : z = x₀
          · exact hzx ▸ Set.mem_insert _ _
          · have : z ∈ U ∪ V := by rw [hcov]; exact hzx
            rcases this with hzU | hzV'
            · exact Set.mem_insert_of_mem _ hzU
            · exact (hzV hzV').elim
        rcases hAB hzA with h1 | h2
        · exact Or.inl (Or.inl h1)
        · have hzx : z ≠ x₀ := fun h => hxB (h ▸ h2)
          have hzU : z ∈ U := by
            rcases Set.mem_insert_iff.mp hzA with rfl | hzU
            · exact (hzx rfl).elim
            · exact hzU
          exact Or.inr ⟨h2, hzU⟩
    have hO₁ne : (Set.univ ∩ O₁).Nonempty := ⟨x₀, trivial, Or.inl hxA⟩
    have hO₂ne : (Set.univ ∩ O₂).Nonempty := by
      rcases hneB with ⟨b, hbA, hbB⟩
      have hbx : b ≠ x₀ := fun h => hxB (h ▸ hbB)
      rcases Set.mem_insert_iff.mp hbA with rfl | hbU
      · exact (hbx rfl).elim
      · exact ⟨b, trivial, hbB, hbU⟩
    obtain ⟨z, _, hz1, hz2⟩ := isPreconnected_univ O₁ O₂ hO₁ hO₂ hOcov hO₁ne hO₂ne
    rcases hz1 with hzA | hzV
    · have : z ∈ insert x₀ U ∩ (A ∩ B) := ⟨Set.mem_insert_of_mem _ hz2.2, hzA, hz2.1⟩
      rw [hABe] at this
      exact this
    · exact Set.disjoint_left.mp hdisj hz2.2 hzV
  rcases hx0_mem with hx1 | hx2
  · exact hmain W₁ W₂ hW₁ hW₂ hsub hne₁ hne₂ hdisjW hx1
  · exact hmain W₂ W₁ hW₂ hW₁ (by rwa [Set.union_comm]) hne₂ hne₁
      (by rwa [Set.inter_comm W₂ W₁]) hx2

private lemma exists_decomp_t1 {X : Type*} [TopologicalSpace X] [T1Space X]
    [ConnectedSpace X] [Nontrivial X] :
    ∃ A B : Set X,
      A ∈ properInfiniteConnected X ∧
      B ∈ properInfiniteConnected X ∧
      A ∪ B = Set.univ := by
  have hinfX : (Set.univ : Set X).Infinite := infinite_univ_of_connected_t1
  by_cases hcut : ∃ x₀ : X, ¬ IsConnected ({x₀}ᶜ : Set X)
  · rcases hcut with ⟨x₀, hnotconn⟩
    obtain ⟨y₀, hy₀⟩ := exists_ne x₀
    have hne_c : ({x₀}ᶜ : Set X).Nonempty := ⟨y₀, hy₀⟩
    have hnotpre : ¬ IsPreconnected ({x₀}ᶜ : Set X) := fun hp => hnotconn ⟨hne_c, hp⟩
    unfold IsPreconnected at hnotpre
    push Not at hnotpre
    rcases hnotpre with ⟨W₁, W₂, hW₁, hW₂, hsub, hne₁, hne₂, hdisjW⟩
    have hco : IsOpen ({x₀}ᶜ : Set X) := isClosed_singleton.isOpen_compl
    let U : Set X := ({x₀}ᶜ : Set X) ∩ W₁
    let V : Set X := ({x₀}ᶜ : Set X) ∩ W₂
    have hUo : IsOpen U := hco.inter hW₁
    have hVo : IsOpen V := hco.inter hW₂
    have hdisj : Disjoint U V := Set.disjoint_iff_inter_eq_empty.mpr (by
      ext z
      simp only [U, V, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hz0, hz1⟩, ⟨_, hz2⟩⟩
      have hmem : z ∈ ({x₀}ᶜ : Set X) ∩ (W₁ ∩ W₂) := ⟨hz0, hz1, hz2⟩
      rw [hdisjW] at hmem
      exact hmem)
    have hcov : U ∪ V = ({x₀}ᶜ : Set X) := by
      ext z
      simp only [U, V, Set.mem_union, Set.mem_inter_iff]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hz
        rcases hsub hz with h1 | h2
        · exact Or.inl ⟨hz, h1⟩
        · exact Or.inr ⟨hz, h2⟩
    have hAconn : IsConnected (insert x₀ U) := isConnected_insert_of_cut hUo hVo hdisj hcov
    have hBconn : IsConnected (insert x₀ V) :=
      isConnected_insert_of_cut hVo hUo hdisj.symm (by rwa [Set.union_comm])
    have hAprop : insert x₀ U ⊂ Set.univ := by
      refine Set.ssubset_univ_iff.mpr fun heq => ?_
      rcases hne₂ with ⟨v, hv0, hv2⟩
      have hvV : v ∈ V := ⟨hv0, hv2⟩
      have hvA : v ∈ insert x₀ U := by rw [heq]; trivial
      rcases Set.mem_insert_iff.mp hvA with rfl | hvU
      · exact hv0 rfl
      · exact Set.disjoint_left.mp hdisj hvU hvV
    have hBprop : insert x₀ V ⊂ Set.univ := by
      refine Set.ssubset_univ_iff.mpr fun heq => ?_
      rcases hne₁ with ⟨u, hu0, hu1⟩
      have huU : u ∈ U := ⟨hu0, hu1⟩
      have huB : u ∈ insert x₀ V := by rw [heq]; trivial
      rcases Set.mem_insert_iff.mp huB with rfl | huV
      · exact hu0 rfl
      · exact Set.disjoint_left.mp hdisj huU huV
    have hAinf : (insert x₀ U).Infinite := by
      rcases hne₁ with ⟨u, hu0, hu1⟩
      have : ConnectedSpace ↥(insert x₀ U) := isConnected_iff_connectedSpace.mp hAconn
      have : Nontrivial ↥(insert x₀ U) :=
        ⟨⟨⟨x₀, Set.mem_insert _ _⟩, ⟨u, Set.mem_insert_of_mem _ ⟨hu0, hu1⟩⟩,
          fun h => (Set.mem_compl_singleton_iff.mp hu0) (congrArg Subtype.val h).symm⟩⟩
      exact Set.infinite_coe_iff.mp (Set.infinite_univ_iff.mp infinite_univ_of_connected_t1)
    have hBinf : (insert x₀ V).Infinite := by
      rcases hne₂ with ⟨v, hv0, hv2⟩
      have : ConnectedSpace ↥(insert x₀ V) := isConnected_iff_connectedSpace.mp hBconn
      have : Nontrivial ↥(insert x₀ V) :=
        ⟨⟨⟨x₀, Set.mem_insert _ _⟩, ⟨v, Set.mem_insert_of_mem _ ⟨hv0, hv2⟩⟩,
          fun h => (Set.mem_compl_singleton_iff.mp hv0) (congrArg Subtype.val h).symm⟩⟩
      exact Set.infinite_coe_iff.mp (Set.infinite_univ_iff.mp infinite_univ_of_connected_t1)
    refine ⟨insert x₀ U, insert x₀ V, ⟨hAprop, hAinf, hAconn⟩, ⟨hBprop, hBinf, hBconn⟩, ?_⟩
    ext z
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_univ, iff_true]
    by_cases hzx : z = x₀
    · exact Or.inl (Or.inl hzx)
    · have : z ∈ U ∪ V := by rw [hcov]; exact hzx
      rcases this with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (Or.inr h2)
  · push Not at hcut
    obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
    refine ⟨({x₀}ᶜ : Set X), ({x₁}ᶜ : Set X), ?_, ?_, ?_⟩
    · refine ⟨Set.ssubset_univ_iff.mpr fun h => ?_, ?_, hcut x₀⟩
      · have : x₀ ∈ ({x₀}ᶜ : Set X) := by rw [h]; trivial
        exact this rfl
      · simpa [Set.compl_eq_univ_diff] using hinfX.sdiff (Set.finite_singleton x₀)
    · refine ⟨Set.ssubset_univ_iff.mpr fun h => ?_, ?_, hcut x₁⟩
      · have : x₁ ∈ ({x₁}ᶜ : Set X) := by rw [h]; trivial
        exact this rfl
      · simpa [Set.compl_eq_univ_diff] using hinfX.sdiff (Set.finite_singleton x₁)
    · ext z
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      by_cases h : z = x₀
      · exact Or.inr (h ▸ hne)
      · exact Or.inl h

private lemma exists_proper_sub_connected {X : Type*} [TopologicalSpace X] [T1Space X]
    {S : Set X} (hSinf : S.Infinite) (hSconn : IsConnected S) :
    ∃ T : Set X, T ⊂ S ∧ T.Infinite ∧ IsConnected T := by
  haveI : ConnectedSpace S := isConnected_iff_connectedSpace.mp hSconn
  haveI : Nontrivial S := by
    have hinf_coe : Infinite S := Set.infinite_coe_iff.mpr hSinf
    exact inferInstance
  obtain ⟨A, _, ⟨hAprop, hAinf, hAconn⟩, _, _⟩ := exists_decomp_t1 (X := S)
  refine ⟨Subtype.val '' A, ?_, hAinf.image (Subtype.val_injective.injOn),
    hAconn.image Subtype.val continuous_subtype_val.continuousOn⟩
  refine ⟨fun x hx => ?_, fun hsub => ?_⟩
  · rcases hx with ⟨y, _, rfl⟩
    exact y.2
  · apply hAprop.ne
    ext y
    simp only [Set.mem_univ, iff_true]
    have hy : y.1 ∈ Subtype.val '' A := hsub y.2
    rcases hy with ⟨z, hzA, hzy⟩
    have : z = y := Subtype.ext hzy
    exact this ▸ hzA

end OMA.P_mo_37411

open OMA.S_mo_37411 OMA.P_mo_37411

theorem OMA.solution : type_of% @OMA.S_mo_37411.main := by
  intro X _ _ _
  refine ⟨exists_decomp_t1, ?_⟩
  have hstep : ∀ (p : { S : Set X // S.Infinite ∧ IsConnected S }),
      ∃ q : { S : Set X // S.Infinite ∧ IsConnected S }, q.1 ⊂ p.1 := by
    intro p
    obtain ⟨T, hTsub, hTinf, hTconn⟩ := exists_proper_sub_connected p.2.1 p.2.2
    exact ⟨⟨T, hTinf, hTconn⟩, hTsub⟩
  have h0 : ∃ q : { S : Set X // S.Infinite ∧ IsConnected S }, q.1 ⊂ (Set.univ : Set X) := by
    obtain ⟨A, _, ⟨hAprop, hAinf, hAconn⟩, _, _⟩ := exists_decomp_t1 (X := X)
    exact ⟨⟨A, hAinf, hAconn⟩, hAprop⟩
  let chain : ℕ → { S : Set X // S.Infinite ∧ IsConnected S } :=
    Nat.rec (Classical.choose h0) (fun _ prev => Classical.choose (hstep prev))
  have hchain_sub : ∀ n, (chain (n + 1)).1 ⊂ (chain n).1 := fun n =>
    Classical.choose_spec (hstep (chain n))
  have hchain_anti : StrictAnti (fun n => (chain n).1) :=
    strictAnti_nat_of_succ_lt hchain_sub
  have hchain_prop : ∀ n, (chain n).1 ⊂ Set.univ := fun n => by
    induction n with
    | zero => exact Classical.choose_spec h0
    | succ k ih => exact (hchain_sub k).trans ih
  have hmem : ∀ n, (chain n).1 ∈ properInfiniteConnected X := fun n =>
    ⟨hchain_prop n, (chain n).2.1, (chain n).2.2⟩
  exact Set.infinite_of_injective_forall_mem hchain_anti.injective hmem

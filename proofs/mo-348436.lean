import OMAStatements.S_mo_348436

namespace MO348436Proof

open CategoryTheory CategoryTheory.Limits

private lemma cantor_not_discrete : ¬ DiscreteTopology (ℕ → Bool) := by
  intro hdisc
  have hopen : IsOpen ({fun _ : ℕ => false} : Set (ℕ → Bool)) :=
    isOpen_discrete _
  rw [isOpen_pi_iff] at hopen
  obtain ⟨I, u, hu, hsub⟩ := hopen (fun _ => false) rfl
  let n : ℕ := I.sup id + 1
  have hn : n ∉ I := by
    intro hmem
    have hle : n ≤ I.sup id := Finset.le_sup (f := id) hmem
    omega
  let f : ℕ → Bool := fun k => if k = n then true else false
  have hf_mem : f ∈ Set.pi (I : Set ℕ) u := by
    intro k hk
    have hkn : k ≠ n := fun h => hn (h ▸ hk)
    have hfk : f k = false := if_neg hkn
    rw [hfk]
    exact (hu k hk).2
  have hfeq : f = fun _ : ℕ => false := Set.mem_singleton_iff.mp (hsub hf_mem)
  have hfn : f n = false := congrFun hfeq n
  simp [f] at hfn

private lemma discrete_not_preserves_countable_products :
    ¬ PreservesLimitsOfShape (Discrete ℕ) TopCat.discrete.{0} := by
  intro hpres
  let D : Discrete ℕ ⥤ Type 0 := Discrete.functor (fun _ => Bool)
  let cType : Cone D :=
    { pt := ℕ → Bool
      π :=
        { app := fun j => TypeCat.ofHom (fun f => f j.as)
          naturality := by
            intro j₁ j₂ m
            rcases j₁ with ⟨n₁⟩
            rcases j₂ with ⟨n₂⟩
            have h : n₁ = n₂ := Discrete.eq_of_hom m
            subst h
            have hm : m = 𝟙 (Discrete.mk n₁) := Subsingleton.elim _ _
            subst hm
            simp } }
  have hcType : IsLimit cType :=
    { lift := fun s => TypeCat.ofHom (fun x n => s.π.app ⟨n⟩ x)
      fac := by
        intro s j
        rcases j with ⟨n⟩
        rfl
      uniq := by
        intro s m hm
        ext x n
        have := ConcreteCategory.congr_hom (hm ⟨n⟩) x
        exact this }
  have hmap : IsLimit (TopCat.discrete.{0}.mapCone cType) :=
    isLimitOfPreserves TopCat.discrete.{0} hcType
  let cTop : Cone (D ⋙ TopCat.discrete.{0}) :=
    { pt := TopCat.of (ℕ → Bool)
      π :=
        { app := fun ⟨n⟩ =>
            TopCat.ofHom (Y := TopCat.discrete.{0}.obj Bool)
              ⟨fun f => f n, continuous_apply n⟩
          naturality := by
            intro j₁ j₂ m
            rcases j₁ with ⟨n₁⟩
            rcases j₂ with ⟨n₂⟩
            have h : n₁ = n₂ := Discrete.eq_of_hom m
            subst h
            have hm : m = 𝟙 (Discrete.mk n₁) := Subsingleton.elim _ _
            subst hm
            simp } }
  have hcTop : IsLimit cTop :=
    { lift := fun s =>
        TopCat.ofHom ⟨fun x n => s.π.app ⟨n⟩ x,
          continuous_pi (fun n => (s.π.app ⟨n⟩).hom.continuous)⟩
      fac := by
        intro s j
        rcases j with ⟨n⟩
        rfl
      uniq := by
        intro s m hm
        ext x n
        have := ConcreteCategory.congr_hom (hm ⟨n⟩) x
        exact this }
  let e : TopCat.discrete.{0}.obj (ℕ → Bool) ≅ TopCat.of (ℕ → Bool) :=
    hmap.conePointUniqueUpToIso hcTop
  apply cantor_not_discrete
  rw [discreteTopology_iff_isOpen_singleton]
  intro f
  have hpre : e.inv ⁻¹' ({e.inv f} : Set (TopCat.discrete.{0}.obj (ℕ → Bool))) = {f} := by
    ext g
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      have h1 := congrArg (fun x => e.hom x) h
      have hg : e.hom (e.inv g) = g := ConcreteCategory.congr_hom e.inv_hom_id g
      have hf : e.hom (e.inv f) = f := ConcreteCategory.congr_hom e.inv_hom_id f
      rw [hg, hf] at h1
      exact h1
    · intro h
      rw [h]
  rw [← hpre]
  exact e.inv.hom.continuous.isOpen_preimage _ (isOpen_discrete _)

private theorem main_proof :
    ¬ DiscreteTopology (ℕ → Bool) ∧
    ¬ PreservesLimitsOfShape (Discrete ℕ) TopCat.discrete.{0} :=
  ⟨cantor_not_discrete, discrete_not_preserves_countable_products⟩

end MO348436Proof

theorem OMA.solution : type_of% @OMA.S_mo_348436.main := MO348436Proof.main_proof

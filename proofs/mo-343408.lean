import OMAStatements.S_mo_343408

open CategoryTheory Limits OMA.S_mo_343408

private lemma cocone_app_eq_of_zigzag {C D : Type} [SmallCategory C] [SmallCategory D] {S : D}
    (t : Cocone ((Functor.const C).obj S)) {j₁ j₂ : C} (h : Zigzag j₁ j₂) :
    t.ι.app j₁ = t.ι.app j₂ := by
  induction h with
  | refl => rfl
  | tail _ hzag ih =>
    rcases hzag with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · have hnat := t.ι.naturality f
      simp only [Functor.const_obj_map, Category.id_comp, Functor.const_obj_obj,
        Category.comp_id] at hnat
      exact ih.trans hnat.symm
    · have hnat := t.ι.naturality f
      simp only [Functor.const_obj_map, Category.id_comp, Functor.const_obj_obj,
        Category.comp_id] at hnat
      exact ih.trans hnat

theorem OMA.solution : type_of% @OMA.S_mo_343408.main := by
  intro C D _ _ _ S
  constructor
  · refine ⟨?_⟩
    refine
      { desc := fun t =>
          Sigma.desc (fun comp =>
            Quotient.liftOn' comp (fun j => t.ι.app j)
              (fun _ _ h => cocone_app_eq_of_zigzag t h))
        fac := fun t j => by
          simp [constCocone]
        uniq := fun t m hm => by
          apply Sigma.hom_ext
          intro comp
          induction comp using Quotient.inductionOn' with
          | h j =>
            simpa [constCocone] using hm j }
  · intro hconn
    have : IsConnected C := hconn
    obtain ⟨j₀⟩ := hconn.is_nonempty
    refine ⟨?_⟩
    refine
      { hom := Sigma.desc (fun _ => 𝟙 S)
        inv := Sigma.ι (fun _ : ConnectedComponents C => S) (ConnectedComponents.mk j₀)
        hom_inv_id := by
          apply Sigma.hom_ext
          intro comp
          induction comp using Quotient.inductionOn' with
          | h j =>
            have heq : ConnectedComponents.mk j = ConnectedComponents.mk j₀ :=
              constant_of_preserves_morphisms ConnectedComponents.mk
                (fun _ _ f => Quotient.sound' (Relation.ReflTransGen.single (Or.inl ⟨f⟩))) j j₀
            simp [heq]
        inv_hom_id := by simp }

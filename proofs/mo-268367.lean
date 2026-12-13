import OMAStatements.S_mo_268367

open CategoryTheory OMA.S_mo_268367

private lemma alg_iff {C : Type} [SmallCategory C] (T : Monad C) (T_hat : Monad (Cᵒᵖ ⥤ Type))
    (e : T.toFunctor ⋙ yoneda ≅ yoneda ⋙ T_hat.toFunctor)
    (hη : ∀ A : C, yoneda.map (T.η.app A) ≫ e.hom.app A = T_hat.η.app (yoneda.obj A))
    (hμ : ∀ A : C, yoneda.map (T.μ.app A) ≫ e.hom.app A =
      e.hom.app (T.obj A) ≫ T_hat.map (e.hom.app A) ≫ T_hat.μ.app (yoneda.obj A))
    (A : C) (a : T.obj A ⟶ A) (α : T_hat.obj (yoneda.obj A) ⟶ yoneda.obj A)
    (hrel : e.hom.app A ≫ α = yoneda.map a) :
    (T_hat.η.app (yoneda.obj A) ≫ α = 𝟙 (yoneda.obj A) ∧
      T_hat.μ.app (yoneda.obj A) ≫ α = T_hat.map α ≫ α) ↔
    (T.η.app A ≫ a = 𝟙 A ∧ T.μ.app A ≫ a = T.map a ≫ a) := by
  have hunit : T_hat.η.app (yoneda.obj A) ≫ α = yoneda.map (T.η.app A ≫ a) := by
    rw [← hη A, Category.assoc, hrel, ← Functor.map_comp]
  have hassocL :
      (e.hom.app (T.obj A) ≫ T_hat.map (e.hom.app A)) ≫ (T_hat.μ.app (yoneda.obj A) ≫ α) =
      yoneda.map (T.μ.app A ≫ a) := by
    calc
      (e.hom.app (T.obj A) ≫ T_hat.map (e.hom.app A)) ≫ (T_hat.μ.app (yoneda.obj A) ≫ α)
          = (e.hom.app (T.obj A) ≫ T_hat.map (e.hom.app A) ≫ T_hat.μ.app (yoneda.obj A)) ≫ α := by
            simp only [Category.assoc]
      _ = (yoneda.map (T.μ.app A) ≫ e.hom.app A) ≫ α := by rw [← hμ A]
      _ = yoneda.map (T.μ.app A) ≫ yoneda.map a := by rw [Category.assoc, hrel]
      _ = yoneda.map (T.μ.app A ≫ a) := by rw [← Functor.map_comp]
  have hassocR :
      (e.hom.app (T.obj A) ≫ T_hat.map (e.hom.app A)) ≫ (T_hat.map α ≫ α) =
      yoneda.map (T.map a ≫ a) := by
    have hnat : yoneda.map (T.map a) ≫ e.hom.app A = e.hom.app (T.obj A) ≫ T_hat.map (yoneda.map a) :=
      e.hom.naturality a
    calc
      (e.hom.app (T.obj A) ≫ T_hat.map (e.hom.app A)) ≫ (T_hat.map α ≫ α)
          = e.hom.app (T.obj A) ≫ (T_hat.map (e.hom.app A) ≫ T_hat.map α) ≫ α := by
            simp only [Category.assoc]
      _ = e.hom.app (T.obj A) ≫ T_hat.map (e.hom.app A ≫ α) ≫ α := by
            rw [← T_hat.toFunctor.map_comp]
      _ = (e.hom.app (T.obj A) ≫ T_hat.map (yoneda.map a)) ≫ α := by
            rw [hrel, Category.assoc]
      _ = (yoneda.map (T.map a) ≫ e.hom.app A) ≫ α := by
            rw [← hnat]
      _ = yoneda.map (T.map a) ≫ yoneda.map a := by
            rw [Category.assoc, hrel]
      _ = yoneda.map (T.map a ≫ a) := by
            rw [← Functor.map_comp]
  have hiso : IsIso (e.hom.app (T.obj A) ≫ T_hat.map (e.hom.app A)) := inferInstance
  constructor
  · rintro ⟨hu, hm⟩
    constructor
    · apply yoneda.map_injective
      rw [← hunit, hu]
      exact (Functor.map_id yoneda A).symm
    · apply yoneda.map_injective
      rw [← hassocL, ← hassocR, hm]
  · rintro ⟨hu, hm⟩
    constructor
    · rw [hunit, hu]
      exact Functor.map_id yoneda A
    · apply (cancel_epi (e.hom.app (T.obj A) ≫ T_hat.map (e.hom.app A))).mp
      rw [hassocL, hassocR, hm]

theorem OMA.solution : type_of% @OMA.S_mo_268367.main := by
  intro C _ T T_hat e hη hμ A
  constructor
  · intro a
    have hrel : e.hom.app A ≫ (e.inv.app A ≫ yoneda.map a.1) = yoneda.map a.1 := by
      rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
    exact (alg_iff T T_hat e hη hμ A a.1 _ hrel).mpr a.2
  · intro α
    obtain ⟨a, ha⟩ := yoneda.map_surjective (e.hom.app A ≫ α.1)
    have hrel : e.hom.app A ≫ α.1 = yoneda.map a := ha.symm
    have ha_alg : T.η.app A ≫ a = 𝟙 A ∧ T.μ.app A ≫ a = T.map a ≫ a :=
      (alg_iff T T_hat e hη hμ A a α.1 hrel).mp α.2
    refine ⟨⟨a, ha_alg⟩, ?_, ?_⟩
    · dsimp only
      rw [← hrel, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
    · intro b hb
      apply Subtype.ext
      apply yoneda.map_injective
      have hb' : e.hom.app A ≫ α.1 = yoneda.map b.1 := by
        rw [hb, ← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
      exact hb'.symm.trans hrel

import OMAStatements.S_mo_35683

/-!
Proof of `OMA.S_mo_35683.main` (MathOverflow 35683).
Credit: @yhay81
-/

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_35683.main := by
  intro C _ F X c' f
  dsimp only
  refine ⟨rfl, fun Z u h hfh => ?_⟩
  rcases u with ⟨ub, uf⟩
  dsimp only at hfh
  subst hfh
  let Y : Grothendieck F := ⟨c', (F.map f).toFunctor.obj X.fiber⟩
  let φ : X ⟶ Y := ⟨f, 𝟙 ((F.map f).toFunctor.obj X.fiber)⟩
  have hobj : (F.map h).toFunctor.obj ((F.map f).toFunctor.obj X.fiber) =
      (F.map (f ≫ h)).toFunctor.obj X.fiber := by
    rw [F.map_comp]
    rfl
  let v : Y ⟶ Z := ⟨h, eqToHom hobj ≫ uf⟩
  refine ⟨v, ⟨rfl, ?_⟩, ?_⟩
  · refine Grothendieck.ext _ _ rfl ?_
    simp only [v, Grothendieck.comp_fiber, Functor.map_id, Category.id_comp,
      ← Category.assoc, eqToHom_trans, eqToHom_refl]
  · rintro ⟨wb, wf⟩ ⟨hw_base, hw_comp⟩
    change wb = h at hw_base
    subst hw_base
    refine Grothendieck.ext _ _ rfl ?_
    have hf : (eqToHom hobj.symm ≫ (F.map wb).toFunctor.map (𝟙 ((F.map f).toFunctor.obj X.fiber)) ≫ wf) = uf := by
      exact eq_of_heq (Grothendieck.Hom.mk.inj hw_comp).2
    simp only [Functor.map_id, Category.id_comp] at hf
    simp only [v, eqToHom_refl, Category.id_comp, ← hf]
    rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

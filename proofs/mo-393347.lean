import OMAStatements.S_mo_393347

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_393347.main := by
  refine ⟨fun M _ => ⟨SingleObj.toEnd M⟩, ?_⟩
  intro C _ _
  let F : SingleObj (End (default : C)) ⥤ C :=
    { obj := fun _ => default
      map := fun f => f
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let G : C ⥤ SingleObj (End (default : C)) :=
    { obj := fun _ => SingleObj.star (End (default : C))
      map := fun {X Y} f =>
        ((eqToHom (Unique.eq_default X).symm ≫ f ≫ eqToHom (Unique.eq_default Y)) : End (default : C))
      map_id := fun X => by
        change eqToHom (Unique.eq_default X).symm ≫ 𝟙 X ≫ eqToHom (Unique.eq_default X) = 𝟙 default
        simp
      map_comp := fun {X Y Z} f g => by
        change eqToHom (Unique.eq_default X).symm ≫ (f ≫ g) ≫ eqToHom (Unique.eq_default Z) =
          (eqToHom (Unique.eq_default X).symm ≫ f ≫ eqToHom (Unique.eq_default Y)) ≫
            (eqToHom (Unique.eq_default Y).symm ≫ g ≫ eqToHom (Unique.eq_default Z))
        simp }
  refine ⟨{
    functor := F
    inverse := G
    unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
      change (f : End (default : C)) ≫ 𝟙 default =
        𝟙 default ≫ ((eqToHom (Unique.eq_default (default : C)).symm ≫ (f : End (default : C)) ≫
          eqToHom (Unique.eq_default (default : C))) : End (default : C))
      simp
      exact Category.comp_id (f : End (default : C)))
    counitIso := NatIso.ofComponents (fun X => eqToIso (Unique.eq_default X).symm) (fun {X Y} f => by
      change (eqToHom (Unique.eq_default X).symm ≫ f ≫ eqToHom (Unique.eq_default Y)) ≫
          eqToHom (Unique.eq_default Y).symm =
        eqToHom (Unique.eq_default X).symm ≫ f
      simp)
    functor_unitIso_comp := fun X => by
      change 𝟙 (default : C) ≫ eqToHom (Unique.eq_default (default : C)).symm = 𝟙 default
      simp
  }⟩

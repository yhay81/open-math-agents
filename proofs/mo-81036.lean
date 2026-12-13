import OMAStatements.S_mo_81036
import Mathlib.Algebra.PresentedMonoid.Basic

open OMA.S_mo_81036 CategoryTheory

private inductive CatRel (C : Type) [Category.{0} C] :
    FreeMonoid (Σ X Y : C, X ⟶ Y) → FreeMonoid (Σ X Y : C, X ⟶ Y) → Prop
  | id (X : C) : CatRel C (FreeMonoid.of ⟨X, X, 𝟙 X⟩) 1
  | comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
      CatRel C (FreeMonoid.of ⟨X, Z, f ≫ g⟩)
        (FreeMonoid.of ⟨Y, Z, g⟩ * FreeMonoid.of ⟨X, Y, f⟩)

theorem OMA.solution : type_of% @OMA.S_mo_81036.main := by
  intro C _
  let M_C := PresentedMonoid (CatRel C)
  let η : C ⥤ SingleObj M_C :=
    { obj := fun _ => SingleObj.star M_C
      map := fun {X Y} f => PresentedMonoid.of (CatRel C) ⟨X, Y, f⟩
      map_id := fun X => by
        change PresentedMonoid.mk (CatRel C) (FreeMonoid.of ⟨X, X, 𝟙 X⟩) =
          PresentedMonoid.mk (CatRel C) 1
        exact PresentedMonoid.mk_eq_mk_of_rel (CatRel.id X)
      map_comp := fun {X Y Z} f g => by
        change PresentedMonoid.mk (CatRel C) (FreeMonoid.of ⟨X, Z, f ≫ g⟩) =
          PresentedMonoid.mk (CatRel C) (FreeMonoid.of ⟨Y, Z, g⟩ * FreeMonoid.of ⟨X, Y, f⟩)
        exact PresentedMonoid.mk_eq_mk_of_rel (CatRel.comp f g) }
  refine ⟨M_C, inferInstance, η, fun M _ F => ?_⟩
  let fMap : (Σ X Y : C, X ⟶ Y) → M := fun ⟨_, _, f⟩ => F.map f
  have hrel : ∀ a b, CatRel C a b → FreeMonoid.lift fMap a = FreeMonoid.lift fMap b := by
    intro a b hab
    cases hab with
    | id X =>
      simp [fMap, SingleObj.id_as_one]
    | comp f g =>
      simp [fMap, SingleObj.comp_as_mul]
  refine ⟨PresentedMonoid.lift fMap hrel, fun {X Y} f => rfl, fun ψ hψ => ?_⟩
  exact PresentedMonoid.toMonoid.unique fMap hrel ψ (fun ⟨X, Y, f⟩ => hψ f)

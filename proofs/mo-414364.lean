import OMAStatements.S_mo_414364
import Mathlib

open CategoryTheory MonoidalCategory BraidedCategory OMA.S_mo_414364

private theorem monInHom_ext {C : Type*} [Category* C] [MonoidalCategory C] {A B : MonIn C}
    {g h : MonInHom A B} (hf : g.f = h.f) : g = h := by cases g; cases h; cases hf; rfl

private theorem augMonInHom_ext {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    {A B : AugMonIn C} {g h : AugMonInHom A B} (hh : g.h = h.h) : g = h := by cases g; cases h; cases hh; rfl

private theorem augCommMonInHom_ext {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    {A B : AugCommMonIn C} {g h : AugCommMonInHom A B} (hh : g.h = h.h) : g = h := by cases g; cases h; cases hh; rfl

private theorem overUnitHom_ext {C : Type*} [Category* C] [MonoidalCategory C] {X Y : OverUnit C}
    {f g : OverUnitHom X Y} (hl : f.left = g.left) : f = g := by cases f; cases g; cases hl; rfl

private theorem tensorHom_def' {C : Type*} [Category* C] [MonoidalCategory C]
    {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    f ⊗ₘ g = (f ▷ X₂) ≫ (Y₁ ◁ g) :=
  tensorHom_def f g

private noncomputable def augToOverObj {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    (M : AugMonIn C) : MonIn (OverUnit C) where
  X := ⟨M.A.X, M.aug.f⟩
  one :=
    { left := M.A.one
      w := M.aug.map_one }
  mul :=
    { left := M.A.mul
      w := M.aug.map_mul }
  one_mul := overUnitHom_ext M.A.one_mul
  mul_one := overUnitHom_ext M.A.mul_one
  mul_assoc := overUnitHom_ext M.A.mul_assoc

private noncomputable def overToAugObj {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    (N : MonIn (OverUnit C)) : AugMonIn C where
  A :=
    { X := N.X.obj
      one := N.one.left
      mul := N.mul.left
      one_mul := congrArg OverUnitHom.left N.one_mul
      mul_one := congrArg OverUnitHom.left N.mul_one
      mul_assoc := congrArg OverUnitHom.left N.mul_assoc }
  aug :=
    { f := N.X.toUnit
      map_one := N.one.w
      map_mul := N.mul.w }

private noncomputable def monEquiv (C : Type*) [Category* C] [MonoidalCategory C] [SymmetricCategory C] :
    AugMonIn C ≌ MonIn (OverUnit C) where
  functor :=
    { obj := augToOverObj
      map := fun φ =>
        { f := { left := φ.h.f, w := congrArg MonInHom.f φ.comp_aug }
          map_one := overUnitHom_ext φ.h.map_one
          map_mul := overUnitHom_ext φ.h.map_mul }
      map_id := fun _ => monInHom_ext (overUnitHom_ext rfl)
      map_comp := fun _ _ => monInHom_ext (overUnitHom_ext rfl) }
  inverse :=
    { obj := overToAugObj
      map := fun ψ =>
        { h :=
            { f := ψ.f.left
              map_one := congrArg OverUnitHom.left ψ.map_one
              map_mul := congrArg OverUnitHom.left ψ.map_mul }
          comp_aug := monInHom_ext ψ.f.w }
      map_id := fun _ => augMonInHom_ext (monInHom_ext rfl)
      map_comp := fun _ _ => augMonInHom_ext (monInHom_ext rfl) }
  unitIso := NatIso.ofComponents (fun M =>
    { hom := { h := { f := 𝟙 M.A.X, map_one := Category.comp_id _, map_mul := by change M.A.mul ≫ 𝟙 M.A.X = (𝟙 M.A.X ⊗ₘ 𝟙 M.A.X) ≫ M.A.mul; rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp] }, comp_aug := monInHom_ext (Category.id_comp _) }
      inv := { h := { f := 𝟙 M.A.X, map_one := Category.comp_id _, map_mul := by change M.A.mul ≫ 𝟙 M.A.X = (𝟙 M.A.X ⊗ₘ 𝟙 M.A.X) ≫ M.A.mul; rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp] }, comp_aug := monInHom_ext (Category.id_comp _) }
      hom_inv_id := augMonInHom_ext (monInHom_ext (Category.id_comp _))
      inv_hom_id := augMonInHom_ext (monInHom_ext (Category.id_comp _)) })
    (fun _ => augMonInHom_ext (monInHom_ext (by change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; simp)))
  counitIso := NatIso.ofComponents (fun N =>
    { hom :=
        { f := { left := 𝟙 N.X.obj, w := Category.id_comp _ }
          map_one := overUnitHom_ext (Category.comp_id _)
          map_mul := overUnitHom_ext (by change N.mul.left ≫ 𝟙 N.X.obj = (𝟙 N.X.obj ⊗ₘ 𝟙 N.X.obj) ≫ N.mul.left; rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]) }
      inv :=
        { f := { left := 𝟙 N.X.obj, w := Category.id_comp _ }
          map_one := overUnitHom_ext (Category.comp_id _)
          map_mul := overUnitHom_ext (by change N.mul.left ≫ 𝟙 N.X.obj = (𝟙 N.X.obj ⊗ₘ 𝟙 N.X.obj) ≫ N.mul.left; rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]) }
      hom_inv_id := monInHom_ext (overUnitHom_ext (Category.id_comp _))
      inv_hom_id := monInHom_ext (overUnitHom_ext (Category.id_comp _)) })
    (fun f => monInHom_ext (overUnitHom_ext (by change f.f.left ≫ 𝟙 _ = 𝟙 _ ≫ f.f.left; simp)))
  functor_unitIso_comp _ := monInHom_ext (overUnitHom_ext (Category.id_comp _))

private noncomputable def commMonEquiv (C : Type*) [Category* C] [MonoidalCategory C] [SymmetricCategory C] :
    AugCommMonIn C ≌ CommMonIn (OverUnit C) where
  functor :=
    { obj := fun M =>
        { toMonIn := augToOverObj ⟨M.A.toMonIn, M.aug⟩
          mul_comm := overUnitHom_ext M.A.mul_comm }
      map := fun φ =>
        { f := { left := φ.h.f, w := congrArg MonInHom.f φ.comp_aug }
          map_one := overUnitHom_ext φ.h.map_one
          map_mul := overUnitHom_ext φ.h.map_mul }
      map_id := fun _ => monInHom_ext (overUnitHom_ext rfl)
      map_comp := fun _ _ => monInHom_ext (overUnitHom_ext rfl) }
  inverse :=
    { obj := fun N =>
        let B := overToAugObj N.toMonIn
        { A := { toMonIn := B.A, mul_comm := congrArg OverUnitHom.left N.mul_comm }
          aug := B.aug }
      map := fun ψ =>
        { h :=
            { f := ψ.f.left
              map_one := congrArg OverUnitHom.left ψ.map_one
              map_mul := congrArg OverUnitHom.left ψ.map_mul }
          comp_aug := monInHom_ext ψ.f.w }
      map_id := fun _ => augCommMonInHom_ext (monInHom_ext rfl)
      map_comp := fun _ _ => augCommMonInHom_ext (monInHom_ext rfl) }
  unitIso := NatIso.ofComponents (fun M =>
    { hom := { h := { f := 𝟙 M.A.X, map_one := Category.comp_id _, map_mul := by change M.A.mul ≫ 𝟙 M.A.X = (𝟙 M.A.X ⊗ₘ 𝟙 M.A.X) ≫ M.A.mul; rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp] }, comp_aug := monInHom_ext (Category.id_comp _) }
      inv := { h := { f := 𝟙 M.A.X, map_one := Category.comp_id _, map_mul := by change M.A.mul ≫ 𝟙 M.A.X = (𝟙 M.A.X ⊗ₘ 𝟙 M.A.X) ≫ M.A.mul; rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp] }, comp_aug := monInHom_ext (Category.id_comp _) }
      hom_inv_id := augCommMonInHom_ext (monInHom_ext (Category.id_comp _))
      inv_hom_id := augCommMonInHom_ext (monInHom_ext (Category.id_comp _)) })
    (fun _ => augCommMonInHom_ext (monInHom_ext (by change _ ≫ 𝟙 _ = 𝟙 _ ≫ _; simp)))
  counitIso := NatIso.ofComponents (fun N =>
    { hom :=
        { f := { left := 𝟙 N.X.obj, w := Category.id_comp _ }
          map_one := overUnitHom_ext (Category.comp_id _)
          map_mul := overUnitHom_ext (by change N.mul.left ≫ 𝟙 N.X.obj = (𝟙 N.X.obj ⊗ₘ 𝟙 N.X.obj) ≫ N.mul.left; rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]) }
      inv :=
        { f := { left := 𝟙 N.X.obj, w := Category.id_comp _ }
          map_one := overUnitHom_ext (Category.comp_id _)
          map_mul := overUnitHom_ext (by change N.mul.left ≫ 𝟙 N.X.obj = (𝟙 N.X.obj ⊗ₘ 𝟙 N.X.obj) ≫ N.mul.left; rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp]) }
      hom_inv_id := monInHom_ext (overUnitHom_ext (Category.id_comp _))
      inv_hom_id := monInHom_ext (overUnitHom_ext (Category.id_comp _)) })
    (fun f => monInHom_ext (overUnitHom_ext (by change f.f.left ≫ 𝟙 _ = 𝟙 _ ≫ f.f.left; simp)))
  functor_unitIso_comp _ := monInHom_ext (overUnitHom_ext (Category.id_comp _))

theorem OMA.solution : type_of% @OMA.S_mo_414364.main := by
  intro C _ _ _
  exact ⟨⟨monEquiv C⟩, ⟨commMonEquiv C⟩⟩

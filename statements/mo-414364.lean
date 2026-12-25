import Mathlib

/-!
# Augmented Monoid and Commutative Monoid Objects in the Over-Category `C_{/1}`

Source: https://mathoverflow.net/questions/414364

MathOverflow question 414364 considers augmented algebras over an `∞`-operad `𝒪`
in a symmetric monoidal `∞`-category `𝒞^⊗`, starting from the canonical equivalence
`Alg_𝒪(𝒞^⊗)_{/1} ≃ Alg_𝒪(𝒞^⊗_{/1})`, where `𝒞^⊗_{/1}` carries the symmetric monoidal
structure induced by the commutative algebra structure on the monoidal unit `1`.

This statement formalizes this exact equivalence in the 1-categorical setting for
any braided/symmetric monoidal category `(C, ⊗, 𝟙_ C)`:
1. The monoidal unit `𝟙_ C` carries a canonical commutative monoid object structure
   `unitCommMon C` with multiplication `λ_{𝟙_ C}` and unit `𝟙 (𝟙_ C)`.
2. The over-category `Over (𝟙_ C)` inherits a canonical `MonoidalCategory` and
   `SymmetricCategory` structure lifting `(C, ⊗, 𝟙_ C)`, with tensor product
   `(X → 𝟙_ C) ⊗ (Y → 𝟙_ C) := (X ⊗ Y) → (𝟙_ C ⊗ 𝟙_ C) → 𝟙_ C` and unit `𝟙 (𝟙_ C)`.
3. For both associative monoid objects and commutative monoid objects, there is an
   equivalence of categories
   - `AugMonCat C ≌ MonCat (Over (𝟙_ C))` (augmented monoids in `C` vs. monoids in `C_{/1}`),
   - `AugCommMonCat C ≌ CommMonCat (Over (𝟙_ C))` (augmented commutative monoids in `C`
     vs. commutative monoids in `C_{/1}`).

What is not stated: Lurie's `∞`-operads, `∞`-categories, the augmented envelope
`Env_aug^⊗(𝒪^⊗)`, or the pullback conjecture `𝒪^⊗ ×_{Fin_*} Fin_*^∨`.

Credit: @yhay81
-/

namespace OMA.S_mo_414364

open CategoryTheory MonoidalCategory BraidedCategory

universe u v

/-- A monoid object in a monoidal category `C`. -/
structure MonIn (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  X : C
  one : 𝟙_ C ⟶ X
  mul : X ⊗ X ⟶ X
  one_mul : (λ_ X).inv ≫ (one ▷ X) ≫ mul = 𝟙 X
  mul_one : (ρ_ X).inv ≫ (X ◁ one) ≫ mul = 𝟙 X
  mul_assoc : (α_ X X X).inv ≫ (mul ▷ X) ≫ mul = (X ◁ mul) ≫ mul

/-- A morphism of monoid objects in `C`. -/
structure MonInHom {C : Type u} [Category.{v} C] [MonoidalCategory C] (A B : MonIn C) where
  f : A.X ⟶ B.X
  map_one : A.one ≫ f = B.one
  map_mul : A.mul ≫ f = (f ⊗ₘ f) ≫ B.mul

/-- Category structure on `MonIn C`. -/
instance monInCategory (C : Type u) [Category.{v} C] [MonoidalCategory C] : Category (MonIn C) where
  Hom := MonInHom
  id A :=
    { f := 𝟙 A.X
      map_one := Category.comp_id _
      map_mul := by rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp] }
  comp g h :=
    { f := g.f ≫ h.f
      map_one := by rw [← Category.assoc, g.map_one, h.map_one]
      map_mul := by rw [← Category.assoc, g.map_mul, Category.assoc, h.map_mul, ← Category.assoc, tensorHom_comp_tensorHom] }
  id_comp g := by cases g; dsimp; congr 1; exact Category.id_comp _
  comp_id g := by cases g; dsimp; congr 1; exact Category.comp_id _
  assoc g h k := by cases g; cases h; cases k; dsimp; congr 1; exact Category.assoc _ _ _

/-- A commutative monoid object in a symmetric monoidal category `C`. -/
structure CommMonIn (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] extends MonIn C where
  mul_comm : (β_ X X).hom ≫ mul = mul

/-- Category structure on `CommMonIn C`. -/
instance commMonInCategory (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] :
    Category (CommMonIn C) where
  Hom A B := MonInHom A.toMonIn B.toMonIn
  id A := (monInCategory C).id A.toMonIn
  comp g h := (monInCategory C).comp g h
  id_comp g := (monInCategory C).id_comp g
  comp_id g := (monInCategory C).comp_id g
  assoc g h k := (monInCategory C).assoc g h k

/-- Canonical commutative monoid object structure on the monoidal unit `𝟙_ C`. -/
noncomputable def unitCommMon (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] : CommMonIn C where
  X := 𝟙_ C
  one := 𝟙 (𝟙_ C)
  mul := (λ_ (𝟙_ C)).hom
  one_mul := by rw [id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  mul_one := by
    rw [whiskerLeft_id, Category.id_comp, unitors_equal, Iso.inv_hom_id]
  mul_assoc := by
    rw [← triangle_assoc_comp_right, ← unitors_equal]
    simp
  mul_comm := by
    rw [braiding_leftUnitor, unitors_equal]

/-- The category of augmented monoid objects `MonIn(C)_{/1}`. -/
structure AugMonIn (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] where
  A : MonIn C
  aug : A ⟶ (unitCommMon C).toMonIn

/-- Morphisms of augmented monoid objects. -/
structure AugMonInHom {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    (A B : AugMonIn C) where
  h : A.A ⟶ B.A
  comp_aug : h ≫ B.aug = A.aug

instance augMonInCategory (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] :
    Category (AugMonIn C) where
  Hom := AugMonInHom
  id A := { h := 𝟙 A.A, comp_aug := Category.id_comp _ }
  comp g h := { h := g.h ≫ h.h, comp_aug := by rw [Category.assoc, h.comp_aug, g.comp_aug] }
  id_comp g := by cases g; dsimp; congr 1; exact Category.id_comp _
  comp_id g := by cases g; dsimp; congr 1; exact Category.comp_id _
  assoc g h k := by cases g; cases h; cases k; dsimp; congr 1; exact Category.assoc _ _ _

/-- The category of augmented commutative monoid objects `CommMonIn(C)_{/1}`. -/
structure AugCommMonIn (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] where
  A : CommMonIn C
  aug : A.toMonIn ⟶ (unitCommMon C).toMonIn

structure AugCommMonInHom {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    (A B : AugCommMonIn C) where
  h : A.A.toMonIn ⟶ B.A.toMonIn
  comp_aug : h ≫ B.aug = A.aug

instance augCommMonInCategory (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] :
    Category (AugCommMonIn C) where
  Hom := AugCommMonInHom
  id A := { h := 𝟙 A.A.toMonIn, comp_aug := Category.id_comp _ }
  comp g h := { h := g.h ≫ h.h, comp_aug := by rw [Category.assoc, h.comp_aug, g.comp_aug] }
  id_comp g := by cases g; dsimp; congr 1; exact Category.id_comp _
  comp_id g := by cases g; dsimp; congr 1; exact Category.comp_id _
  assoc g h k := by cases g; cases h; cases k; dsimp; congr 1; exact Category.assoc _ _ _

/-- The over-category `C_{/1}` as a wrapper type carrying the induced symmetric monoidal structure. -/
structure OverUnit (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  obj : C
  toUnit : obj ⟶ 𝟙_ C

structure OverUnitHom {C : Type u} [Category.{v} C] [MonoidalCategory C] (X Y : OverUnit C) where
  left : X.obj ⟶ Y.obj
  w : left ≫ Y.toUnit = X.toUnit

instance overUnitCategory (C : Type u) [Category.{v} C] [MonoidalCategory C] : Category (OverUnit C) where
  Hom := OverUnitHom
  id X := { left := 𝟙 X.obj, w := Category.id_comp _ }
  comp f g := { left := f.left ≫ g.left, w := by rw [Category.assoc, g.w, f.w] }
  id_comp f := by cases f; dsimp; congr 1; exact Category.id_comp _
  comp_id f := by cases f; dsimp; congr 1; exact Category.comp_id _
  assoc f g h := by cases f; cases g; cases h; dsimp; congr 1; exact Category.assoc _ _ _

/-- The induced monoidal category structure on `OverUnit C`. -/
noncomputable instance overUnitMonoidalStruct (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] :
    MonoidalCategoryStruct (OverUnit C) where
  tensorObj X Y := ⟨X.obj ⊗ Y.obj, (X.toUnit ⊗ₘ Y.toUnit) ≫ (λ_ (𝟙_ C)).hom⟩
  tensorUnit := ⟨𝟙_ C, 𝟙 (𝟙_ C)⟩
  tensorHom f g :=
    { left := f.left ⊗ₘ g.left
      w := by rw [← Category.assoc, tensorHom_comp_tensorHom, f.w, g.w] }
  whiskerLeft X _ _ g :=
    { left := X.obj ◁ g.left
      w := by
        change (X.obj ◁ g.left) ≫ (X.toUnit ⊗ₘ _) ≫ (λ_ (𝟙_ C)).hom = (X.toUnit ⊗ₘ _) ≫ (λ_ (𝟙_ C)).hom
        rw [← id_tensorHom, ← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, g.w] }
  whiskerRight f Y :=
    { left := f.left ▷ Y.obj
      w := by
        change (f.left ▷ Y.obj) ≫ (_ ⊗ₘ Y.toUnit) ≫ (λ_ (𝟙_ C)).hom = (_ ⊗ₘ Y.toUnit) ≫ (λ_ (𝟙_ C)).hom
        rw [← tensorHom_id, ← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, f.w] }
  associator X Y Z :=
    let hassoc : (α_ X.obj Y.obj Z.obj).hom ≫ (X.toUnit ⊗ₘ ((Y.toUnit ⊗ₘ Z.toUnit) ≫ (λ_ (𝟙_ C)).hom)) ≫ (λ_ (𝟙_ C)).hom =
        (((X.toUnit ⊗ₘ Y.toUnit) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ Z.toUnit) ≫ (λ_ (𝟙_ C)).hom := by
      have hm : (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom =
          𝟙_ C ◁ (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom := (unitCommMon C).mul_assoc
      have hL : X.toUnit ⊗ₘ ((Y.toUnit ⊗ₘ Z.toUnit) ≫ (λ_ (𝟙_ C)).hom) =
          (X.toUnit ⊗ₘ (Y.toUnit ⊗ₘ Z.toUnit)) ≫ (𝟙_ C ◁ (λ_ (𝟙_ C)).hom) := by
        rw [← id_tensorHom]
        have h := (tensorHom_comp_tensorHom X.toUnit (Y.toUnit ⊗ₘ Z.toUnit) (𝟙 (𝟙_ C)) (λ_ (𝟙_ C)).hom).symm
        rwa [Category.comp_id] at h
      have hR : ((X.toUnit ⊗ₘ Y.toUnit) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ Z.toUnit =
          ((X.toUnit ⊗ₘ Y.toUnit) ⊗ₘ Z.toUnit) ≫ ((λ_ (𝟙_ C)).hom ▷ 𝟙_ C) := by
        rw [← tensorHom_id]
        have h := (tensorHom_comp_tensorHom (X.toUnit ⊗ₘ Y.toUnit) Z.toUnit (λ_ (𝟙_ C)).hom (𝟙 (𝟙_ C))).symm
        rwa [Category.comp_id] at h
      have h1 : (α_ X.obj Y.obj Z.obj).hom ≫ (X.toUnit ⊗ₘ (Y.toUnit ⊗ₘ Z.toUnit)) =
          ((X.toUnit ⊗ₘ Y.toUnit) ⊗ₘ Z.toUnit) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom := by
        simp
      rw [hL, hR, Category.assoc, Category.assoc, reassoc_of% h1, ← hm, Iso.hom_inv_id_assoc]
    { hom := { left := (α_ X.obj Y.obj Z.obj).hom, w := hassoc }
      inv :=
        { left := (α_ X.obj Y.obj Z.obj).inv
          w := by
            change (α_ X.obj Y.obj Z.obj).inv ≫ (((X.toUnit ⊗ₘ Y.toUnit) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ Z.toUnit) ≫ (λ_ (𝟙_ C)).hom =
              (X.toUnit ⊗ₘ ((Y.toUnit ⊗ₘ Z.toUnit) ≫ (λ_ (𝟙_ C)).hom)) ≫ (λ_ (𝟙_ C)).hom
            rw [← hassoc, Iso.inv_hom_id_assoc] }
      hom_inv_id := (show ∀ {a b : OverUnitHom _ _}, a.left = b.left → a = b from fun {a b} h => by cases a; cases b; cases h; rfl) (α_ X.obj Y.obj Z.obj).hom_inv_id
      inv_hom_id := (show ∀ {a b : OverUnitHom _ _}, a.left = b.left → a = b from fun {a b} h => by cases a; cases b; cases h; rfl) (α_ X.obj Y.obj Z.obj).inv_hom_id }
  leftUnitor X :=
    { hom :=
        { left := (λ_ X.obj).hom
          w := by
            change (λ_ X.obj).hom ≫ X.toUnit = (𝟙 (𝟙_ C) ⊗ₘ X.toUnit) ≫ (λ_ (𝟙_ C)).hom
            rw [id_tensorHom, ← leftUnitor_naturality] }
      inv :=
        { left := (λ_ X.obj).inv
          w := by
            change (λ_ X.obj).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ X.toUnit) ≫ (λ_ (𝟙_ C)).hom = X.toUnit
            rw [id_tensorHom, leftUnitor_naturality, Iso.inv_hom_id_assoc] }
      hom_inv_id := (show ∀ {a b : OverUnitHom _ _}, a.left = b.left → a = b from fun {a b} h => by cases a; cases b; cases h; rfl) (λ_ X.obj).hom_inv_id
      inv_hom_id := (show ∀ {a b : OverUnitHom _ _}, a.left = b.left → a = b from fun {a b} h => by cases a; cases b; cases h; rfl) (λ_ X.obj).inv_hom_id }
  rightUnitor X :=
    { hom :=
        { left := (ρ_ X.obj).hom
          w := by
            change (ρ_ X.obj).hom ≫ X.toUnit = (X.toUnit ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom
            rw [tensorHom_id, unitors_equal, ← rightUnitor_naturality] }
      inv :=
        { left := (ρ_ X.obj).inv
          w := by
            change (ρ_ X.obj).inv ≫ (X.toUnit ⊗ₘ 𝟙 (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom = X.toUnit
            rw [tensorHom_id, unitors_equal, rightUnitor_naturality, Iso.inv_hom_id_assoc] }
      hom_inv_id := (show ∀ {a b : OverUnitHom _ _}, a.left = b.left → a = b from fun {a b} h => by cases a; cases b; cases h; rfl) (ρ_ X.obj).hom_inv_id
      inv_hom_id := (show ∀ {a b : OverUnitHom _ _}, a.left = b.left → a = b from fun {a b} h => by cases a; cases b; cases h; rfl) (ρ_ X.obj).inv_hom_id }

noncomputable instance overUnitMonoidal (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] :
    MonoidalCategory (OverUnit C) :=
  let eqH : ∀ {X Y : OverUnit C} {a b : OverUnitHom X Y}, a.left = b.left → a = b :=
    fun {X Y a b} h => by cases a; cases b; cases h; rfl
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X₁ X₂ => eqH (id_tensorHom_id X₁.obj X₂.obj))
    (id_tensorHom := fun X _ _ f => eqH (id_tensorHom X.obj f.left))
    (tensorHom_id := fun f Y => eqH (tensorHom_id f.left Y.obj))
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => eqH (tensorHom_comp_tensorHom f₁.left f₂.left g₁.left g₂.left))
    (associator_naturality := fun f₁ f₂ f₃ => eqH (associator_naturality f₁.left f₂.left f₃.left))
    (leftUnitor_naturality := fun f => eqH (by
      change (𝟙 (𝟙_ C) ⊗ₘ f.left) ≫ (λ_ _).hom = (λ_ _).hom ≫ f.left
      rw [id_tensorHom]; exact leftUnitor_naturality f.left))
    (rightUnitor_naturality := fun f => eqH (by
      change (f.left ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ _).hom = (ρ_ _).hom ≫ f.left
      rw [tensorHom_id]; exact rightUnitor_naturality f.left))
    (pentagon := fun W X Y Z => eqH (by
      change ((α_ W.obj X.obj Y.obj).hom ⊗ₘ 𝟙 Z.obj) ≫ (α_ W.obj (X.obj ⊗ Y.obj) Z.obj).hom ≫
        (𝟙 W.obj ⊗ₘ (α_ X.obj Y.obj Z.obj).hom) =
        (α_ (W.obj ⊗ X.obj) Y.obj Z.obj).hom ≫ (α_ W.obj X.obj (Y.obj ⊗ Z.obj)).hom
      rw [tensorHom_id, id_tensorHom]; exact pentagon W.obj X.obj Y.obj Z.obj))
    (triangle := fun X Y => eqH (by
      change (α_ X.obj (𝟙_ C) Y.obj).hom ≫ (𝟙 X.obj ⊗ₘ (λ_ Y.obj).hom) = (ρ_ X.obj).hom ⊗ₘ 𝟙 Y.obj
      rw [id_tensorHom, tensorHom_id]; exact triangle X.obj Y.obj))

/-- The induced symmetric monoidal category structure on `OverUnit C`. -/
noncomputable instance overUnitSymmetric (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] :
    SymmetricCategory (OverUnit C) where
  braiding X Y :=
    { hom :=
        { left := (β_ X.obj Y.obj).hom
          w := by
            change (β_ X.obj Y.obj).hom ≫ (Y.toUnit ⊗ₘ X.toUnit) ≫ (λ_ (𝟙_ C)).hom =
              (X.toUnit ⊗ₘ Y.toUnit) ≫ (λ_ (𝟙_ C)).hom
            have hmc : (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom := (unitCommMon C).mul_comm
            rw [← braiding_naturality_assoc, hmc] }
      inv :=
        { left := (β_ X.obj Y.obj).inv
          w := by
            change (β_ X.obj Y.obj).inv ≫ (X.toUnit ⊗ₘ Y.toUnit) ≫ (λ_ (𝟙_ C)).hom =
              (Y.toUnit ⊗ₘ X.toUnit) ≫ (λ_ (𝟙_ C)).hom
            have hmc : (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom := (unitCommMon C).mul_comm
            have hb : (β_ X.obj Y.obj).hom ≫ (Y.toUnit ⊗ₘ X.toUnit) ≫ (λ_ (𝟙_ C)).hom =
              (X.toUnit ⊗ₘ Y.toUnit) ≫ (λ_ (𝟙_ C)).hom := by
              rw [← braiding_naturality_assoc, hmc]
            rw [← hb, Iso.inv_hom_id_assoc] }
      hom_inv_id := (show ∀ {a b : OverUnitHom _ _}, a.left = b.left → a = b from fun {a b} h => by cases a; cases b; cases h; rfl) (β_ X.obj Y.obj).hom_inv_id
      inv_hom_id := (show ∀ {a b : OverUnitHom _ _}, a.left = b.left → a = b from fun {a b} h => by cases a; cases b; cases h; rfl) (β_ X.obj Y.obj).inv_hom_id }
  braiding_naturality_right X _ _ f := (show ∀ {a b : OverUnitHom _ _}, a.left = b.left → a = b from fun {a b} h => by cases a; cases b; cases h; rfl) (braiding_naturality_right X.obj f.left)
  braiding_naturality_left f Y := (show ∀ {a b : OverUnitHom _ _}, a.left = b.left → a = b from fun {a b} h => by cases a; cases b; cases h; rfl) (braiding_naturality_left f.left Y.obj)
  hexagon_forward X Y Z := (show ∀ {a b : OverUnitHom _ _}, a.left = b.left → a = b from fun {a b} h => by cases a; cases b; cases h; rfl) (hexagon_forward X.obj Y.obj Z.obj)
  hexagon_reverse X Y Z := (show ∀ {a b : OverUnitHom _ _}, a.left = b.left → a = b from fun {a b} h => by cases a; cases b; cases h; rfl) (hexagon_reverse X.obj Y.obj Z.obj)
  symmetry X Y := (show ∀ {a b : OverUnitHom _ _}, a.left = b.left → a = b from fun {a b} h => by cases a; cases b; cases h; rfl) (SymmetricCategory.symmetry X.obj Y.obj)

theorem main : ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C], Nonempty (AugMonIn C ≌ MonIn (OverUnit C)) ∧ Nonempty (AugCommMonIn C ≌ CommMonIn (OverUnit C)) := by sorry

end OMA.S_mo_414364

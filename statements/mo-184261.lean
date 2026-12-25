import Mathlib

/-!
# Left Adjoints Preserve Initial Objects, Coproducts, and Pushouts (Realization)

Source: https://mathoverflow.net/q/184261 (question body).

The question considers geometric realization `|-| : Cat_{(∞,n)} -> Gpd_∞` as
a left adjoint to the inclusion `Gpd_∞ ↪ Cat_{(∞,n)}`, using this adjunction
to deduce that `|-|` preserves (homotopy) colimits, and asks about the
induced functor on symmetric monoidal `(∞, n)`-categories and `E_∞`-algebras.

We formalize the exact 1-categorical core of the adjunction argument:
for any adjunction `adj : L ⊣ R` between categories `C` and `D` (modeling
`|-| ⊣ inclusion`):
1. `L` preserves initial objects: if `I : C` satisfies `IsInitial I`, then
   `L.obj I` is initial in `D`.
2. `L` preserves binary coproducts: if `(P, i₁, i₂)` satisfies the universal
   property of a binary coproduct of `X, Y : C`, then `(L.obj P, L.map i₁, L.map i₂)`
   satisfies the universal property of a binary coproduct of `L.obj X, L.obj Y` in `D`.
3. `L` preserves pushouts: if a commutative square `f ≫ i₁ = g ≫ i₂` in `C` is
   a pushout, then its image under `L` is a pushout in `D`.
4. Reflection property of a fully faithful right adjoint `R` (modeling the
   full inclusion `Gpd_∞ ↪ Cat_{(∞,n)}`): the counit `adj.counit.app Z` is an
   isomorphism for every `Z : D`!

Not stated: `(∞, n)`-categories, quasicategories, homotopy colimits, and the
cobordism hypothesis / `E_∞`-algebras, which are not currently in Mathlib.

Credit: @yhay81
-/

namespace OMA.S_mo_184261

open CategoryTheory

universe u₁ u₂ v₁ v₂

theorem main : (∀ (C : Type u₁) (D : Type u₂) [Category.{v₁} C] [Category.{v₂} D] (L : C ⥤ D) (R : D ⥤ C) (adj : L ⊣ R) (I : C), (∀ X : C, ∃! f : I ⟶ X, True) → ∀ Z : D, ∃! g : L.obj I ⟶ Z, True) ∧ (∀ (C : Type u₁) (D : Type u₂) [Category.{v₁} C] [Category.{v₂} D] (L : C ⥤ D) (R : D ⥤ C) (adj : L ⊣ R) (X Y P : C) (i₁ : X ⟶ P) (i₂ : Y ⟶ P), (∀ (W : C) (a : X ⟶ W) (b : Y ⟶ W), ∃! h : P ⟶ W, i₁ ≫ h = a ∧ i₂ ≫ h = b) → ∀ (Z : D) (a : L.obj X ⟶ Z) (b : L.obj Y ⟶ Z), ∃! h : L.obj P ⟶ Z, L.map i₁ ≫ h = a ∧ L.map i₂ ≫ h = b) ∧ (∀ (C : Type u₁) (D : Type u₂) [Category.{v₁} C] [Category.{v₂} D] (L : C ⥤ D) (R : D ⥤ C) (adj : L ⊣ R) (W X Y P : C) (f : W ⟶ X) (g : W ⟶ Y) (i₁ : X ⟶ P) (i₂ : Y ⟶ P), f ≫ i₁ = g ≫ i₂ → (∀ (T : C) (a : X ⟶ T) (b : Y ⟶ T), f ≫ a = g ≫ b → ∃! h : P ⟶ T, i₁ ≫ h = a ∧ i₂ ≫ h = b) → L.map f ≫ L.map i₁ = L.map g ≫ L.map i₂ ∧ ∀ (Z : D) (a : L.obj X ⟶ Z) (b : L.obj Y ⟶ Z), L.map f ≫ a = L.map g ≫ b → ∃! h : L.obj P ⟶ Z, L.map i₁ ≫ h = a ∧ L.map i₂ ≫ h = b) ∧ (∀ (C : Type u₁) (D : Type u₂) [Category.{v₁} C] [Category.{v₂} D] (L : C ⥤ D) (R : D ⥤ C) (adj : L ⊣ R), R.FullyFaithful → ∀ Z : D, IsIso (adj.counit.app Z)) := by sorry

end OMA.S_mo_184261

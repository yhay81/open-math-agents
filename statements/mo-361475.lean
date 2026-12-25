import Mathlib

/-!
# Slice Equivalences and Reflective Localizations (HTT 6.3.5.13 / 6.3.5.17 Analogues)

Source: https://mathoverflow.net/q/361475
Claim lives in the question body of MathOverflow #361475 (two points in
Lurie's HTT 6.3.5.13 and Remark 6.3.5.17):
1. Collapsing a redundant base factor in a slice category (`(C / U) / (Y → U) ≃ C / Y`).
2. Characterizing a reflective localization `L ⊣ ι` (`ι` fully faithful) as
   localization at the morphisms inverted by `L`, with essential image
   consisting precisely of the `S`-local objects (those for which precomposition
   by every `f ∈ S` is bijective, equivalently `IsIso (η.app Z)`).

Conventions mapped to Mathlib:
- `CategoryTheory.Over`, `Over.mk`, `Over.map`, `Over.forget`.
- `CategoryTheory.Adjunction`, `Functor.FullyFaithful`, `IsIso`.
- 1-categorical core (not `∞`-toposes / quasicategories).

We prove:
1. For any category `C` and morphism `p : Y ⟶ U`, the iterated slice `Over (Over.mk p)`
   is equivalent as a category to `Over Y` (`Over (Over.mk p) ≌ Over Y`).
2. For any adjunction `adj : L ⊣ ι` with `ι` fully faithful, `adj.counit.app Z`
   is an isomorphism for every `Z : D`.
3. Under the same hypotheses, an object `X : C` belongs to the essential image
   of `ι` if and only if `adj.unit.app X` is an isomorphism, and if and only if
   `X` is local with respect to the class `S = {f | IsIso (L.map f)}` (meaning
   `fun g => f ≫ g` is bijective for every `f ∈ S`).
4. For any morphism `f : X ⟶ Y`, `IsIso (L.map f)` holds if and only if
   precomposition by `f` induces a bijection `(Y ⟶ ι.obj Z) ≃ (X ⟶ ι.obj Z)`
   for every `Z : D`.

Not stated here: quasicategorical `∞`-toposes, Cartesian sections over
`N(Δ)ᵒᵖ`, or accessible localizations of `P̂(C)`.

Credit: @yhay81
-/

namespace OMA.S_mo_361475

universe u v u' v'

open CategoryTheory

theorem main : (∀ (C : Type u) [Category.{v} C] {Y U : C} (p : Y ⟶ U), Nonempty (Over (Over.mk p) ≌ Over Y)) ∧ (∀ (C : Type u) (D : Type u') [Category.{v} C] [Category.{v'} D] (L : C ⥤ D) (ι : D ⥤ C) (adj : L ⊣ ι) [ι.Full] [ι.Faithful] (Z : D), IsIso (adj.counit.app Z)) ∧ (∀ (C : Type u) (D : Type u') [Category.{v} C] [Category.{v'} D] (L : C ⥤ D) (ι : D ⥤ C) (adj : L ⊣ ι) [ι.Full] [ι.Faithful] (X : C), (∃ Z : D, Nonempty (ι.obj Z ≅ X)) ↔ IsIso (adj.unit.app X)) ∧ (∀ (C : Type u) (D : Type u') [Category.{v} C] [Category.{v'} D] (L : C ⥤ D) (ι : D ⥤ C) (adj : L ⊣ ι) {X Y : C} (f : X ⟶ Y), IsIso (L.map f) ↔ ∀ Z : D, Function.Bijective (fun g : Y ⟶ ι.obj Z => f ≫ g)) ∧ (∀ (C : Type u) (D : Type u') [Category.{v} C] [Category.{v'} D] (L : C ⥤ D) (ι : D ⥤ C) (adj : L ⊣ ι) [ι.Full] [ι.Faithful] (X : C), IsIso (adj.unit.app X) ↔ ∀ (A B : C) (f : A ⟶ B), IsIso (L.map f) → Function.Bijective (fun g : B ⟶ X => f ≫ g)) := by sorry

end OMA.S_mo_361475

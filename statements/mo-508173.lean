import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.RingTheory.Finiteness.Defs

/-!
Formalization of MathOverflow question 508173 (Q1):
"Projectives and injectives in hom-finite abelian categories"
https://mathoverflow.net/questions/508173

Let `k` be a field and `C` an essentially small abelian `k`-linear category with
enough projectives and enough injectives such that `Hom_C(X, Y)` is finite-dimensional
over `k` for all `X, Y ∈ C`. Is the full subcategory `proj C` of projective objects
always equivalent to the full subcategory `inj C` of injective objects?
-/

namespace OMA.S_mo_508173

open CategoryTheory

theorem main :
    ∀ (k : Type) [Field k] (C : Type 1) [Category.{0} C]
      [EssentiallySmall.{0} C] [Abelian C] [Linear k C]
      [EnoughProjectives C] [EnoughInjectives C],
      (∀ X Y : C, Module.Finite k (X ⟶ Y)) →
      Nonempty (ObjectProperty.FullSubcategory (fun X : C => Projective X) ≌
        ObjectProperty.FullSubcategory (fun X : C => Injective X)) := by
  sorry

end OMA.S_mo_508173

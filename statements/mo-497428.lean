import Mathlib

/-!
# Idempotent Monads and Commuting Reflective Localizations (MO 497428)

Source: https://mathoverflow.net/q/497428
Claim lives in Answer A[0]:
- Answer A[0] considers two localizations—Bousfield homology rationalization `L = (-)_ℚ` and
  group completion `K = (-)^+`—and observes that because `L` preserves finite products (hence
  preserves `K`-local objects, i.e., infinite loop spaces) and the rest follows formally from
  general properties of idempotent monads, one obtains `(F_ℚ)^+_ℚ ≃ F^+_ℚ`.

Conventions mapped to Mathlib:
- Let `C` be a category (`[Category.{v} C]`).
- Define a bundled structure `IdemLocalization C` capturing an idempotent monad / reflective
  localization: an endofunctor `F : C ⥤ C` with a natural transformation `η : 𝟭 C ⟶ F` such that
  for every `X : C`, `IsIso (η.app (F.obj X))`, `IsIso (F.map (η.app X))`, and
  `F.map (η.app X) = η.app (F.obj X)`.
- Say `X : C` is `L`-local if `IsIso (L.η.app X)`, and `f : X ⟶ Y` is an `L`-equivalence if
  `IsIso (L.F.map f)`.
- We prove for any two idempotent localizations `L, K : IdemLocalization C`:
  1. **Answer A[0]'s formula `(F_ℚ)^+_ℚ ≅ F^+_ℚ`**: if `K.F` preserves `L`-equivalences
     (`∀ {X Y} (f : X ⟶ Y), IsIso (L.F.map f) → IsIso (L.F.map (K.F.map f))`), then
     `K.F ⋙ L.F` is naturally isomorphic to `L.F ⋙ K.F ⋙ L.F` (explicitly via the natural
     transformation `X ↦ L.F.map (K.F.map (L.η.app X))`).
  2. **Composite idempotent localization**: if in addition `L.F` preserves `K`-local objects
     (`∀ Y : C, IsIso (K.η.app Y) → IsIso (K.η.app (L.F.obj Y))`), then the composite
     `M := K.F ⋙ L.F` with unit `ηM.app X := K.η.app X ≫ L.η.app (K.F.obj X)` satisfies all
     idempotent-localization axioms: `IsIso (ηM.app (M.obj X))`, `IsIso (M.map (ηM.app X))`, and
     `M.map (ηM.app X) = ηM.app (M.obj X)` (in fact, `ηM` exhibits `M` as the localization at
     simultaneously `L`-local and `K`-local objects:
     `IsIso (ηM.app X) ↔ IsIso (L.η.app X) ∧ IsIso (K.η.app X)`).
  3. **Universal property**: for any object `Z : C` that is both `L`-local and `K`-local,
     precomposition with `ηM.app X` gives a bijection `(M.obj X ⟶ Z) ≃ (X ⟶ Z)`.
  4. **Commutation when `K` preserves `L`-local objects**: if `K.F` also preserves `L`-local
     objects, then `K.F ⋙ L.F ≅ L.F ⋙ K.F` naturally!

What is not stated: the existence of Bousfield homology rationalization in an arbitrary
`∞`-topos, or whether group completion of a homologically rational `E_∞`-space is itself
homologically rational.

Credit: @yhay81
-/

namespace OMA.S_mo_497428

open CategoryTheory

universe v u

/-- An idempotent monad (reflective localization) on a category `C`, presented by its endofunctor
`F` and unit `η : 𝟭 C ⟶ F` with `η_{FX}` and `F(η_X)` equal isomorphisms. -/
structure IdemLocalization (C : Type u) [Category.{v} C] where
  F : C ⥤ C
  η : 𝟭 C ⟶ F
  isIso_η_app_obj : ∀ X : C, IsIso (η.app (F.obj X))
  isIso_map_η_app : ∀ X : C, IsIso (F.map (η.app X))
  map_η_eq_η_obj : ∀ X : C, F.map (η.app X) = η.app (F.obj X)

/-- Formal idempotent-monad properties behind `(F_ℚ)^+_ℚ ≅ F^+_ℚ` and double localization. -/
theorem main : ∀ (C : Type u) [Category.{v} C] (L K : IdemLocalization C), (∀ {X Y : C} (f : X ⟶ Y), IsIso (L.F.map f) → IsIso (L.F.map (K.F.map f))) → Nonempty ((K.F ⋙ L.F) ≅ (L.F ⋙ K.F ⋙ L.F)) ∧ ((∀ Y : C, IsIso (K.η.app Y) → IsIso (K.η.app (L.F.obj Y))) → let M : C ⥤ C := K.F ⋙ L.F; let ηM : 𝟭 C ⟶ M := K.η ≫ Functor.whiskerLeft K.F L.η; (∀ X : C, IsIso (ηM.app (M.obj X)) ∧ IsIso (M.map (ηM.app X)) ∧ M.map (ηM.app X) = ηM.app (M.obj X)) ∧ (∀ X : C, IsIso (ηM.app X) ↔ IsIso (L.η.app X) ∧ IsIso (K.η.app X)) ∧ (∀ X Z : C, IsIso (L.η.app Z) → IsIso (K.η.app Z) → Function.Bijective (fun g : M.obj X ⟶ Z => ηM.app X ≫ g)) ∧ ((∀ Y : C, IsIso (L.η.app Y) → IsIso (L.η.app (K.F.obj Y))) → Nonempty ((K.F ⋙ L.F) ≅ (L.F ⋙ K.F)))) := by sorry

end OMA.S_mo_497428

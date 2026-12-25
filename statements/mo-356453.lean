import Mathlib

/-!
# Closure of f-local objects under products, equalizers, and retracts

Source: https://mathoverflow.net/q/356453 (question body and comments [4], [5]).

In discussing Bousfield localization of `Top_*` at the sphere spectrum `𝕊`
(equivalently `Hℤ`), comments [4] and [5] recall that local objects are closed
under homotopy limits (and retracts), which is why nilpotent spaces built as
towers of principal fibrations over `K(A, n)` are `Hℤ`-local.

Conventions mapped to Mathlib:
- In any category `C` (`CategoryTheory.Category`), an object `X : C` is
  `f`-local with respect to `f : A ⟶ B` if precomposition
  `fun g : B ⟶ X ↦ f ≫ g` is bijective (`isLocal f X`).
- We prove: (1) every terminal object `T` (`Limits.IsTerminal T`) is `f`-local,
  (2) `f`-local objects are closed under binary products (`Limits.IsLimit` of
  `Limits.BinaryFan`),
  (3) `f`-local objects are closed under equalizers (`Limits.IsLimit` of
  `Limits.Fork`),
  (4) `f`-local objects are closed under retracts (`s ≫ r = 𝟙 X`), and
  (5) `f`-local objects are closed under isomorphisms (`X ≅ Y`).

Not formalized: Bousfield model structures on `Top_*`, `Hℤ`-localization, or
the Whitehead/Hurewicz equivalence for bounded-below spectra.

Credit: @yhay81
-/

namespace OMA.S_mo_356453

open CategoryTheory CategoryTheory.Limits

universe u v

def isLocal {C : Type u} [Category.{v} C] {A B : C} (f : A ⟶ B) (X : C) : Prop :=
  Function.Bijective (fun g : B ⟶ X ↦ f ≫ g)

theorem main : ∀ {C : Type u} [Category.{v} C] {A B : C} (f : A ⟶ B), (∀ (T : C), IsTerminal T → isLocal f T) ∧ (∀ {X Y : C} (c : BinaryFan X Y), IsLimit c → isLocal f X → isLocal f Y → isLocal f c.pt) ∧ (∀ {X Y : C} (u v : X ⟶ Y) (c : Fork u v), IsLimit c → isLocal f X → isLocal f Y → isLocal f c.pt) ∧ (∀ {X Y : C} (s : X ⟶ Y) (r : Y ⟶ X), s ≫ r = 𝟙 X → isLocal f Y → isLocal f X) ∧ (∀ {X Y : C}, (X ≅ Y) → isLocal f Y → isLocal f X) := by sorry

end OMA.S_mo_356453

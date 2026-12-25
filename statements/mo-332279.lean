import Mathlib

/-!
# Categorical / Morita-Equivalence Bridge Invariance (Caramello's Theory)

Source: https://mathoverflow.net/q/332279 (question body and comments).

The question asks about applications of Olivia Caramello's unifying theory of
Grothendieck topoi (in particular, the bridge technique transferring invariant
properties across Morita-equivalent theories) to the Langlands program and
other areas.

We formalize the foundational categorical-equivalence invariance theorem (the
abstract bridge principle) for any equivalence of categories `e : C ≌ D`:
1. `e.functor` preserves and reflects isomorphisms:
   `IsIso (e.functor.map f) ↔ IsIso f`.
2. `e.functor` preserves and reflects monomorphisms:
   `Mono (e.functor.map f) ↔ Mono f`.
3. `e.functor` preserves and reflects epimorphisms:
   `Epi (e.functor.map f) ↔ Epi f`.
4. `e.functor` preserves initial and terminal objects:
   `IsInitial X → Nonempty (IsInitial (e.functor.obj X))` and
   `IsTerminal X → Nonempty (IsTerminal (e.functor.obj X))`.
5. `e.functor` transfers automorphism groups via a multiplicative group
   isomorphism `CategoryTheory.Aut X ≃* CategoryTheory.Aut (e.functor.obj X)`.

Not stated: Grothendieck topoi, classifying topoi of geometric theories,
Caramello's full topos-theoretic bridge theorem, and applications to the
Langlands correspondence.

Credit: @yhay81
-/

namespace OMA.S_mo_332279

open CategoryTheory CategoryTheory.Limits

universe u

theorem main : ∀ (C D : Type u) [Category.{u} C] [Category.{u} D] (e : C ≌ D), (∀ {X Y : C} (f : X ⟶ Y), (IsIso (e.functor.map f) ↔ IsIso f) ∧ (Mono (e.functor.map f) ↔ Mono f) ∧ (Epi (e.functor.map f) ↔ Epi f)) ∧ (∀ X : C, (IsInitial X → Nonempty (IsInitial (e.functor.obj X))) ∧ (IsTerminal X → Nonempty (IsTerminal (e.functor.obj X)))) ∧ (∀ X : C, Nonempty (Aut X ≃* Aut (e.functor.obj X))) := by sorry

end OMA.S_mo_332279

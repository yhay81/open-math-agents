import Mathlib

/-!
# Adjunction unit criterion for fully faithful pullback functors and t-exactness shifts

Source: https://mathoverflow.net/q/439806 (question body and comment [0]).

The question asks whether the `t`-exact shifted smooth pullback
`f^*[d] : D_hol(Y) → D_hol(X)` is fully faithful on the abelian category of
holonomic `D`-modules. Comment [0] explains that the proof reduces to checking
that the adjunction unit map `M → f_* f^* M` is an isomorphism.

Conventions mapped to Mathlib:
- Using `CategoryTheory.Adjunction` (`adj : L ⊣ R` for `L : C ⥤ D`, `R : D ⥤ C`),
  we prove: (1) `L.FullyFaithful` is equivalent to `IsIso adj.unit`
  (specifically, `IsIso adj.unit → Nonempty L.FullyFaithful`, and conversely
  `L.Full` and `L.Faithful` imply `IsIso adj.unit`!),
  (2) when `IsIso adj.unit`, for all `X, Y : C`, `adj.unit.app Y` yields a
  bijection `(X ⟶ Y) ≃ (L.obj X ⟶ L.obj Y)` matching `L.map`, and
  (3) cohomological shift arithmetic for `f^*[d]`: if `F` sends `[a, b]` into
  `[a - d, b - d]`, then shifting by `+d` sends `[a, b]` back into `[a, b]`.

Not formalized: derived categories of holonomic `D`-modules or Beilinson's
gluing theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_439806

open CategoryTheory

universe u₁ v₁ u₂ v₂

theorem main : ∀ {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R), (IsIso adj.unit → (∀ X Y : C, Function.Bijective (fun f : X ⟶ Y ↦ L.map f))) ∧ ((∀ X Y : C, Function.Bijective (fun f : X ⟶ Y ↦ L.map f)) → IsIso adj.unit) ∧ (∀ (a b d k : ℤ), (a - d ≤ k - d ∧ k - d ≤ b - d) ↔ (a ≤ k ∧ k ≤ b)) := by sorry

end OMA.S_mo_439806

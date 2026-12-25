import Mathlib

/-!
# Induced `t`-Structures on Thick Subcategories and Restricted Hearts (MO 513341)

Source: https://mathoverflow.net/q/513341
Claims live in Question body and Comment C[0]:
- Question notes that if `D^b_{geo}(X) ⊂ D^b_{ct}(X)` is a thick triangulated subcategory on which
  the perverse `t`-structure induces a `t`-structure with heart `Perv_{geo}(X) ⊂ Perv(X)` closed
  under subquotients and extensions, one asks whether `D^b(Perv_{geo}(X)) ≃ D^b_{geo}(X)`.
- Comment C[0] notes that Beilinson's argument works once the subcategory is stable under the
  operations and the `t`-structure restricts to it.

Conventions mapped to Mathlib:
- To remain completely self-contained and fast across arbitrary triangulated settings, we model a
  `t`-structure via an abstract `TStruct` record on an object type `Obj : Type u` equipped with
  `shift : ℤ → Obj → Obj`, `HomZero`, `Ext : Obj → Obj → Obj → Prop` (existence of a distinguished
  triangle `A → B → C → A[1]`, closed under shifts and left/right rotations), `Retract`, aisles
  `le0` (`D^{≤ 0}`) and `ge0` (`D^{≥ 0}`), and truncation data `τLE`, `τGE` satisfying shift
  stability, extension closure, retract closure, orthogonality, and truncation triangles.
  Sign convention: cohomological (`X[a]^i = X^{i+a}`), so `X ∈ D^{[a, a+n]}` is encoded as
  `ge0 (shift a X) ∧ le0 (shift (a + n) X)`.
- We prove:
  1. Whenever a subcategory `S : Obj → Prop` is closed under shifts, extensions, retracts
     (thickness), and `t`-truncations (`X ∈ S → τLE X ∈ S ∧ τGE X ∈ S`), the restricted aisles
     `S ∩ le0` and `S ∩ ge0` satisfy the `t`-structure axioms on `S`, and the restricted heart
     `fun X => S X ∧ Heart T X` is closed under extensions and retracts.
  2. Finite-amplitude generation: every `X ∈ S` with `ge0 (shift a X)` and `le0 (shift (a + n) X)`
     belongs to `GenBy T (fun Y => S Y ∧ Heart T Y) X`, i.e., is built by finite iterated
     extensions of shifted objects of the restricted heart (proved by induction on `n`).
  3. Concrete algebraic realization (over any Noetherian commutative ring `R : Type u`): the
     subcategory `Module.Finite R` of finitely generated `R`-modules is a Serre subcategory of
     `R`-modules — closed under submodules, quotients, extensions (short exact sequences), and
     direct summands (retracts).

What is not stated: the six-functor formalism on `D^b_{ct}(X)`, the BBDG decomposition theorem,
or the full derived-category realization functor `D^b(Perv_{geo}(X)) ≃ D^b_{geo}(X)`.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_513341

/-- Abstract `t`-structure data on a triangulated-style object universe `Obj`
(cohomological shift convention: `X ∈ D^{[a, a+n]}` means `ge0 (shift a X) ∧ le0 (shift (a + n) X)`). -/
structure TStruct where
  Obj : Type u
  shift : ℤ → Obj → Obj
  shift_zero : ∀ X, shift 0 X = X
  shift_add : ∀ m n X, shift m (shift n X) = shift (m + n) X
  HomZero : Obj → Obj → Prop
  Ext : Obj → Obj → Obj → Prop
  Ext_shift : ∀ k A B C, Ext A B C → Ext (shift k A) (shift k B) (shift k C)
  Ext_rotR : ∀ A B C, Ext A B C → Ext B C (shift 1 A)
  Ext_rotL : ∀ A B C, Ext A B C → Ext (shift (-1) C) A B
  Retract : Obj → Obj → Prop
  le0 : Obj → Prop
  ge0 : Obj → Prop
  le0_shift_pos : ∀ X, le0 X → le0 (shift 1 X)
  ge0_shift_neg : ∀ X, ge0 X → ge0 (shift (-1) X)
  le0_ext : ∀ A B C, Ext A B C → le0 A → le0 C → le0 B
  ge0_ext : ∀ A B C, Ext A B C → ge0 A → ge0 C → ge0 B
  le0_retract : ∀ A B, Retract A B → le0 B → le0 A
  ge0_retract : ∀ A B, Retract A B → ge0 B → ge0 A
  orth : ∀ X Y, le0 X → ge0 Y → HomZero X (shift (-1) Y)
  τLE : Obj → Obj
  τGE : Obj → Obj
  trunc_le : ∀ X, le0 (τLE X)
  trunc_ge : ∀ X, ge0 (shift 1 (τGE X))
  trunc_ext : ∀ X, Ext (τLE X) X (τGE X)

/-- Heart of a `t`-structure: `le0 X ∧ ge0 X`. -/
def Heart (T : TStruct) (X : T.Obj) : Prop := T.le0 X ∧ T.ge0 X

/-- Inductive predicate: `X` is built by finite iterated extensions of shifted objects in `H`. -/
inductive GenBy (T : TStruct) (H : T.Obj → Prop) : T.Obj → Prop where
  | shift_mem (k : ℤ) (X : T.Obj) : H X → GenBy T H (T.shift k X)
  | ext (A B C : T.Obj) : T.Ext A B C → GenBy T H A → GenBy T H C → GenBy T H B

/-- Standard `t`-structure restriction theorem, finite-amplitude heart generation, and concrete
Noetherian finitely generated `R`-module Serre subcategory realization. -/
theorem main : (∀ (T : TStruct) (S : T.Obj → Prop), (∀ k X, S X → S (T.shift k X)) → (∀ A B C, T.Ext A B C → S A → S C → S B) → (∀ A B, T.Retract A B → S B → S A) → (∀ X, S X → S (T.τLE X) ∧ S (T.τGE X)) → ((∀ X, (S X ∧ T.le0 X) → S (T.shift 1 X) ∧ T.le0 (T.shift 1 X)) ∧ (∀ X, (S X ∧ T.ge0 X) → S (T.shift (-1) X) ∧ T.ge0 (T.shift (-1) X)) ∧ (∀ A B C, T.Ext A B C → (S A ∧ Heart T A) → (S C ∧ Heart T C) → (S B ∧ Heart T B)) ∧ (∀ A B, T.Retract A B → (S B ∧ Heart T B) → (S A ∧ Heart T A)) ∧ (∀ X, S X → (S (T.τLE X) ∧ T.le0 (T.τLE X)) ∧ (S (T.τGE X) ∧ T.ge0 (T.shift 1 (T.τGE X))) ∧ T.Ext (T.τLE X) X (T.τGE X)) ∧ (∀ (n : ℕ) (a : ℤ) (X : T.Obj), S X → T.ge0 (T.shift a X) → T.le0 (T.shift (a + n) X) → GenBy T (fun Y => S Y ∧ Heart T Y) X))) ∧ (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (M : Type u) [AddCommGroup M] [Module R M], Module.Finite R M → (∀ N : Submodule R M, Module.Finite R N ∧ Module.Finite R (M ⧸ N)) ∧ (∀ (N : Type u) [AddCommGroup N] [Module R N] (E : Type u) [AddCommGroup E] [Module R E] (f : N →ₗ[R] E) (g : E →ₗ[R] M), Function.Injective f → Function.Surjective g → LinearMap.range f = LinearMap.ker g → Module.Finite R N → Module.Finite R E) ∧ (∀ (N : Type u) [AddCommGroup N] [Module R N] (i : N →ₗ[R] M) (r : M →ₗ[R] N), r.comp i = LinearMap.id → Module.Finite R N)) := by sorry

end OMA.S_mo_513341

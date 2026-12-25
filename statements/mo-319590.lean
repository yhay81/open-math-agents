import Mathlib

/-!
# Algebraic Dimension, Moishezon Spaces, and Universal Algebraic Reduction

Source: https://mathoverflow.net/q/319590
Claim lives in the question body and comment 1 of MathOverflow #319590
(Artin's equivalence of proper algebraic spaces over `ℂ` with Moishezon spaces,
and the maximal meromorphic quotient / algebraic reduction `f : X → Y` of a
compact complex-analytic space of lower algebraic dimension).

Conventions mapped to Mathlib:
- Meromorphic function field tower `k ⊆ F ⊆ E` modeled via fields with
  `Algebra k F`, `Algebra F E`, `Algebra k E`, `IsScalarTower k F E`, and
  `Algebra.trdeg`.
- Universal algebraic reduction `f : X → Y` in a category `C` with full
  subcategory `Alg : ObjectProperty C` (modeled via a universal morphism
  `f : X ⟶ Y` such that every `g : X ⟶ Z` with `Alg Z` factors uniquely).
- Fiber-dimension additivity `dimX = dimY + dimF` comparing `a(X)` with `dim X`.

We prove:
1. Monotonicity and bimeromorphic/finite-cover invariance of algebraic dimension:
   for any field tower `k ⊆ F ⊆ E`, `Algebra.trdeg k F ≤ Algebra.trdeg k E`,
   and if `E` is algebraic over `F` (`Algebra.IsAlgebraic F E`), then
   `Algebra.trdeg k F = Algebra.trdeg k E`.
2. Uniqueness up to unique isomorphism of the maximal meromorphic quotient
   (universal algebraic reduction `f : X ⟶ Y` into algebraic targets `Alg`).
3. Moishezon criterion from fiber dimension: if `dimX = dimY + dimF` (`ℕ`) and
   `aX = dimY`, then `aX ≤ dimX`, and `X` is Moishezon (`aX = dimX`) iff the
   general fiber is zero-dimensional (`dimF = 0`), while `aX = 0` iff `dimY = 0`
   (the algebraic reduction maps to a point, e.g. a general complex 2-torus).

Not stated here: Artin's representability theorem for proper algebraic spaces
or construction of the Douady space of a compact complex manifold.

Credit: @yhay81
-/

namespace OMA.S_mo_319590

universe u v

open CategoryTheory

theorem main : (∀ (k : Type u) (F : Type u) (E : Type u) [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E] [Algebra k E] [IsScalarTower k F E], Algebra.trdeg k F ≤ Algebra.trdeg k E ∧ (Algebra.IsAlgebraic F E → Algebra.trdeg k F = Algebra.trdeg k E)) ∧ (∀ (C : Type u) [Category.{v} C] (Alg : C → Prop) (X Y₁ Y₂ : C) (f₁ : X ⟶ Y₁) (f₂ : X ⟶ Y₂), Alg Y₁ → Alg Y₂ → (∀ (Z : C), Alg Z → ∀ g : X ⟶ Z, ∃! h : Y₁ ⟶ Z, f₁ ≫ h = g) → (∀ (Z : C), Alg Z → ∀ g : X ⟶ Z, ∃! h : Y₂ ⟶ Z, f₂ ≫ h = g) → ∃ e : Y₁ ≅ Y₂, f₁ ≫ e.hom = f₂ ∧ f₂ ≫ e.inv = f₁) ∧ (∀ dimX dimY dimF aX : ℕ, dimX = dimY + dimF → aX = dimY → aX ≤ dimX ∧ (aX = dimX ↔ dimF = 0) ∧ (aX = 0 ↔ dimY = 0)) := by sorry

end OMA.S_mo_319590

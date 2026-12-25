import Mathlib

/-!
# Left-Adjoint Extension Uniqueness and Zeroth Hochschild Homology Trace Property

Source: https://mathoverflow.net/q/408852 (question body and comments).

The question discusses Costello's universal open-closed TCFT obtained by a
(homotopy) left Kan extension along `O → OC`, and comment C3 notes that for an
algebra `A`, the value of the 2D factorization homology on the circle `S¹` is
its Hochschild homology `HH_*(A)`.

We formalize two exact categorical and homological theorems behind these
statements:
1. Uniqueness of left adjoints (abstract universal property behind left Kan
   extensions `Lan_i ⊣ i^*`): if `L₁ ⊣ R` and `L₂ ⊣ R` are two adjunctions
   with the same right adjoint `R : D ⥤ C`, then `L₁` and `L₂` are naturally
   isomorphic (`Nonempty (L₁ ≅ L₂)`).
2. Universal property of zeroth Hochschild homology `HH_0(A) = A ⧸ [A, A]`
   (the value on the circle `S¹`): for any associative `k`-algebra `A` over a
   commutative ring `k`, define the commutator submodule
   `commSub k A = Submodule.span k { x | ∃ a b : A, x = a * b - b * a }`.
   Then a `k`-linear functional `tr : A →ₗ[k] M` vanishes on `commSub k A`
   **iff** `tr` is cyclic/central (`∀ a b : A, tr (a * b) = tr (b * a)`), and
   every cyclic functional factors uniquely through the quotient
   `A →ₗ[k] A ⧸ commSub k A`.

Not stated: homotopy left Kan extensions of `A_∞`-categories, higher Hochschild
homology `HH_*(A)`, and locally constant factorization algebras on 2-manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_408852

open CategoryTheory

universe u

/-- Commutator submodule `[A, A]` of a `k`-algebra `A`. -/
def commSub (k A : Type u) [CommRing k] [Ring A] [Algebra k A] : Submodule k A :=
  Submodule.span k { x : A | ∃ a b : A, x = a * b - b * a }

theorem main : (∀ (C D : Type u) [Category.{u} C] [Category.{u} D] (L₁ L₂ : C ⥤ D) (R : D ⥤ C), (L₁ ⊣ R) → (L₂ ⊣ R) → Nonempty (L₁ ≅ L₂)) ∧ (∀ (k A M : Type u) [CommRing k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M] (tr : A →ₗ[k] M), (commSub k A ≤ LinearMap.ker tr ↔ ∀ a b : A, tr (a * b) = tr (b * a)) ∧ ((∀ a b : A, tr (a * b) = tr (b * a)) → ∃! f : (A ⧸ commSub k A) →ₗ[k] M, ∀ a : A, f (Submodule.Quotient.mk a) = tr a)) := by sorry

end OMA.S_mo_408852

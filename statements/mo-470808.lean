import Mathlib

/-!
# Fundamental Groupoid Functoriality and Universal Grothendieck Group of (N, +)

Source: https://mathoverflow.net/q/470808 (question body).

The question relates causal-net condensation `H_S = L_S ∘ P` (composing a
functor `L_S : Cat → Set` with the path-category functor `P : Top → Cat`) with
Segal `K`-theory `K_S` built from a symmetric monoidal / permutative category.

We formalize the two exact foundational functoriality and universal-property
theorems behind these two sides:
1. Functoriality of the fundamental groupoid `FundamentalGroupoid : TopCat → Cat`
   (the homotopy quotient of the path category `P(X)`):
   - Identity preservation: `FundamentalGroupoid.fundamentalGroupoidFunctor.map (𝟙 X) = 𝟙 _`
     (on objects and morphisms),
   - Composition preservation:
     `FundamentalGroupoid.fundamentalGroupoidFunctor.map (f ≫ g) = map f ≫ map g`,
   - Every morphism in `FundamentalGroupoid X` is an isomorphism (`IsIso γ`).
2. Group-completion universal property for the permutative skeleton `(ℕ, +)`
   (the canonical example `K_0(FinSet) = ℤ` of Segal `K`-theory): for every
   additive commutative group `G` and every additive monoid homomorphism
   `f : ℕ →+ G`, there exists a unique additive group homomorphism
   `g : ℤ →+ G` satisfying `∀ n : ℕ, g (n : ℤ) = f n`.

Not stated: causal-net condensation (arXiv:2201.08963), Segal `Γ`-space
delooping, and comparison between `H_S` and `K_S`.

Credit: @yhay81
-/

namespace OMA.S_mo_470808

open CategoryTheory

universe u

theorem main : (∀ (X Y Z : TopCat.{u}) (f : X ⟶ Y) (g : Y ⟶ Z), FundamentalGroupoid.fundamentalGroupoidFunctor.map (𝟙 X) = 𝟙 (FundamentalGroupoid.fundamentalGroupoidFunctor.obj X) ∧ FundamentalGroupoid.fundamentalGroupoidFunctor.map (f ≫ g) = FundamentalGroupoid.fundamentalGroupoidFunctor.map f ≫ FundamentalGroupoid.fundamentalGroupoidFunctor.map g ∧ ∀ (x y : FundamentalGroupoid X) (γ : x ⟶ y), IsIso γ) ∧ (∀ (G : Type u) [AddCommGroup G] (f : ℕ →+ G), ∃! g : ℤ →+ G, ∀ n : ℕ, g (n : ℤ) = f n) := by sorry

end OMA.S_mo_470808

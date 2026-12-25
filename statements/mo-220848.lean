import Mathlib

/-!
# Eckmann-Hilton Principle for 2-Tuply Monoidal Structures and Matrix Dual Snake Equations

Source: https://mathoverflow.net/q/220848 (question body).

The question asks about classical `n`-category proofs of special cases of the
Baez-Dolan tangle hypothesis, which identifies framed `n`-tangles in `n + k`
dimensions with the free `k`-tuply monoidal `n`-category with duals on one
object.

We formalize the two algebraic pillars of `k ≥ 2`-tuply monoidal categories
with duals:
1. Strict Eckmann-Hilton theorem: if a type `M` carries two binary operations
   `mul₁, mul₂ : M → M → M` sharing a common two-sided unit `e : M` and
   satisfying the interchange law
   `mul₂ (mul₁ a b) (mul₁ c d) = mul₁ (mul₂ a c) (mul₂ b d)`, then
   `mul₁ = mul₂`, and the common operation is both commutative and associative
   (explaining why `k ≥ 2`-tuply monoidal structures collapse to braided /
   commutative structures).
2. Uniqueness of duals (in any monoid with evaluation/coevaluation identity
   or, in concrete linear algebra, matrix dualization / snake identity):
   for every `A : Matrix (Fin m) (Fin n) R` over a commutative ring `R`,
   - transpose is contravariant and involutive: `(A * B).transpose = B.transpose * A.transpose`
     and `A.transpose.transpose = A`,
   - snake / zig-zag identity for the canonical coevaluation
     `coev = fun i j : Fin n => if i = j then 1 else 0` and evaluation
     `ev(x, y) = dotProduct x y`:
     `∑ j : Fin n, A i j * dotProduct (Pi.single j 1) x = A.mulVec x i`,
   - cyclicity of the categorical trace (closed loops):
     `Matrix.trace (C * D) = Matrix.trace (D * C)`.

Not stated: weak `n`-categories with coherence 2-morphisms, framed 2-tangles
in `ℝ^4`, and Lurie's `(∞, n)`-categorical cobordism hypothesis proof.

Credit: @yhay81
-/

namespace OMA.S_mo_220848

universe u

theorem main : (∀ (M : Type u) (mul₁ mul₂ : M → M → M) (e : M), (∀ a : M, mul₁ e a = a ∧ mul₁ a e = a ∧ mul₂ e a = a ∧ mul₂ a e = a) → (∀ a b c d : M, mul₂ (mul₁ a b) (mul₁ c d) = mul₁ (mul₂ a c) (mul₂ b d)) → (∀ a b : M, mul₁ a b = mul₂ a b ∧ mul₁ a b = mul₁ b a) ∧ (∀ a b c : M, mul₁ (mul₁ a b) c = mul₁ a (mul₁ b c))) ∧ (∀ (R : Type u) [CommRing R] (m n k : ℕ) (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin k) R) (C : Matrix (Fin m) (Fin n) R) (D : Matrix (Fin n) (Fin m) R) (x : Fin n → R), (A * B).transpose = B.transpose * A.transpose ∧ A.transpose.transpose = A ∧ (∀ i : Fin m, (∑ j : Fin n, A i j * dotProduct (Pi.single j 1) x) = A.mulVec x i) ∧ Matrix.trace (C * D) = Matrix.trace (D * C)) := by sorry

end OMA.S_mo_220848

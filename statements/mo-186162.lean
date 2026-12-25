import Mathlib

/-!
# Lie Operad Jacobi/Leibniz Laws, Component Dimensions, and Formal Residue Vanishing

Source: https://mathoverflow.net/q/186162 (question body).

The question discusses Beilinson-Drinfeld's de Rham version of Cohen's theorem
identifying the chiral operad on the canonical bundle `ω_X` of a smooth curve
with the `Lie` operad.

We formalize three exact algebraic theorems underlying the `Lie` operad and
canonical-bundle residue pairing:
1. Lie bracket in any associative `R`-algebra `A` (`lieBr a b = a * b - b * a`):
   - alternating: `lieBr a a = 0`,
   - skew-symmetry: `lieBr a b = -lieBr b a`,
   - Jacobi identity: `lieBr (lieBr a b) c + lieBr (lieBr b c) a + lieBr (lieBr c a) b = 0`,
   - adjoint derivation (Leibniz) rule: `lieBr a (b * c) = lieBr a b * c + b * lieBr a c`.
2. `Lie` operad arity dimensions `lieDim n = (n - 1).factorial`:
   `lieDim (n + 1) = n * lieDim n` for `1 ≤ n`, and `lieDim 1 = 1`,
   `lieDim 2 = 1`, `lieDim 3 = 2`, `lieDim 4 = 6`.
3. Algebraic residue vanishing on exact derivatives for Laurent polynomials
   `p : LaurentPolynomial R` (modeling `ω_X` on a punctured formal disk):
   define `res0 p = p.coeff (-1)`. For every `k : ℤ` and `a : R`,
   `res0 (LaurentPolynomial.C ((k : R) * a) * LaurentPolynomial.T (k - 1) 1) = 0`
   (the exact reason `d : O → ω` drops to the residue functional on `ω / dO`!).

Not stated: Beilinson-Drinfeld chiral algebras, right `D_X`-modules on the Ran
space, and `∞`-operad versions of Cohen's theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_186162

universe u

/-- Commutator Lie bracket `[a, b] = a b - b a` in an associative ring. -/
def lieBr {A : Type u} [Ring A] (a b : A) : A :=
  a * b - b * a

/-- Arity-`n` dimension `(n - 1)!` of the `Lie` operad. -/
def lieDim (n : ℕ) : ℕ :=
  (n - 1).factorial

/-- Formal residue at `0`: coefficient of `T^{-1}` in a Laurent polynomial. -/
noncomputable def res0 {R : Type u} [CommRing R] (p : LaurentPolynomial R) : R :=
  p.coeff (-1)

theorem main : (∀ (A : Type u) [Ring A] (a b c : A), lieBr a a = 0 ∧ lieBr a b = -lieBr b a ∧ lieBr (lieBr a b) c + lieBr (lieBr b c) a + lieBr (lieBr c a) b = 0 ∧ lieBr a (b * c) = lieBr a b * c + b * lieBr a c) ∧ (∀ n : ℕ, 1 ≤ n → lieDim (n + 1) = n * lieDim n) ∧ (lieDim 1 = 1 ∧ lieDim 2 = 1 ∧ lieDim 3 = 2 ∧ lieDim 4 = 6) ∧ (∀ (R : Type u) [CommRing R] (k : ℤ) (a : R), res0 (LaurentPolynomial.C ((k : R) * a) * LaurentPolynomial.T (k - 1)) = 0) := by sorry

end OMA.S_mo_186162

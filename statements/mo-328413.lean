import Mathlib

/-!
# Characteristic-p Differential Operator, Vanishing p-Curvature, and Cartier Coefficient Map

Source: https://mathoverflow.net/q/328413 (question body and answer).

The question asks about developments in Mochizuki's `p`-adic Teichmuller theory;
the answer highlights dormant opers, logarithmic connections with vanishing
`p`-curvature, and Cartier operators in positive characteristic.

We formalize the foundational positive-characteristic differential calculus on
`Polynomial R` over a commutative ring `R` of prime characteristic `p`:
1. Iterated derivative on monomials: for all `k, n : ℕ` and `a : R`,
   `(Polynomial.derivative^[k]) (Polynomial.monomial n a) =
   Polynomial.monomial (n - k) ((Nat.descFactorial n k : R) * a)`.
2. Vanishing `p`-curvature of `d/dX` in characteristic `p`: for every
   `f : Polynomial R`, `(Polynomial.derivative^[p]) f = 0`.
3. Frobenius `p`-linearity of `d/dX`: for all `f, g : Polynomial R`,
   `Polynomial.derivative (f ^ p * g) = f ^ p * Polynomial.derivative g`.
4. Cartier coefficient map `cartierCoeff p f m = f.coeff (p * m + (p - 1))`:
   it is additive, `a^p`-linear under scalar multiplication, and annihilates
   every exact derivative (`cartierCoeff p (Polynomial.derivative g) m = 0`).

Not stated: dormant indigenous bundles on algebraic curves, Mochizuki's
`p`-adic Teichmuller theory, and Higgs-de Rham flows.

Credit: @yhay81
-/

namespace OMA.S_mo_328413

universe u

/-- `m`-th coefficient of the Cartier operator on `Polynomial R` in characteristic `p`. -/
def cartierCoeff {R : Type u} [CommRing R] (p : ℕ) (f : Polynomial R) (m : ℕ) : R :=
  f.coeff (p * m + (p - 1))

theorem main : ∀ (p : ℕ) (R : Type u) [CommRing R] [CharP R p], p.Prime → (∀ (k n : ℕ) (a : R), (Polynomial.derivative^[k]) (Polynomial.monomial n a) = Polynomial.monomial (n - k) ((Nat.descFactorial n k : R) * a)) ∧ (∀ f : Polynomial R, (Polynomial.derivative^[p]) f = 0) ∧ (∀ f g : Polynomial R, Polynomial.derivative (f ^ p * g) = f ^ p * Polynomial.derivative g) ∧ (∀ (f g : Polynomial R) (a : R) (m : ℕ), cartierCoeff p (f + g) m = cartierCoeff p f m + cartierCoeff p g m ∧ cartierCoeff p (Polynomial.C (a ^ p) * g) m = a ^ p * cartierCoeff p g m ∧ cartierCoeff p (Polynomial.derivative g) m = 0) := by sorry

end OMA.S_mo_328413

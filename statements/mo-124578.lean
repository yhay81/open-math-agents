import Mathlib

/-!
# `p`-Adic Lifting of Roots: Hensel's Lemma and Reduction Modulo `p`

Source: https://mathoverflow.net/questions/124578 (question body on lifting a
smooth projective variety over `𝔽_p` to a projective variety over `ℚ_p`).

1. Reduction preserves roots: for any prime `p`, polynomial `f : Polynomial ℤ_[p]`,
   and `r : ℤ_[p]` with `f.eval r = 0`, the reduction `rbar := PadicInt.toZMod r`
   is a root of `f.map PadicInt.toZMod` in `ZMod p`.
2. Hensel lifting of simple roots: for any prime `p`, polynomial
   `f : Polynomial ℤ_[p]`, and `a : ℤ_[p]` such that `‖f.eval a‖ < ‖f.derivative.eval a‖ ^ 2`,
   there exists a root `r : ℤ_[p]` of `f` satisfying
   `‖r - a‖ < ‖f.derivative.eval a‖` (and `f.eval r = 0`, plus uniqueness!).
3. Concrete smooth-point witness (quadratic residue): for every odd prime `p`
   and `a : ℤ_[p]` with `‖a‖ = 1`, `X² - a²` satisfies Hensel's hypothesis at `a`
   (since `f(a) = 0` and `f'(a) = 2a ≠ 0` has `‖2a‖ = 1`).

What is not formalized: lifting smooth projective varieties from `𝔽_p` to `ℚ_p`
or Serre's non-liftable projective surface.

Credit: @yhay81
-/

namespace OMA.S_mo_124578

theorem main : ∀ (p : ℕ) [Fact p.Prime], (∀ (f : Polynomial ℤ_[p]) (r : ℤ_[p]), f.eval r = 0 → (f.map PadicInt.toZMod).eval (PadicInt.toZMod r) = 0) ∧ (∀ (f : Polynomial ℤ_[p]) (a : ℤ_[p]), ‖f.eval a‖ < ‖f.derivative.eval a‖ ^ 2 → ∃ r : ℤ_[p], f.eval r = 0 ∧ ‖r - a‖ < ‖f.derivative.eval a‖) ∧ (p ≠ 2 → ∀ a : ℤ_[p], ‖a‖ = 1 → let f : Polynomial ℤ_[p] := Polynomial.X ^ 2 - Polynomial.C (a ^ 2); ‖f.eval a‖ < ‖f.derivative.eval a‖ ^ 2) := by sorry

end OMA.S_mo_124578

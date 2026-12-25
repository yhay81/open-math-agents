import Mathlib

/-!
# Graded-Commutative Cohomology Rings: Odd-Degree Squares and `ℤ/2ℤ` Parity

Source: https://mathoverflow.net/questions/126309 (question body on the graded
cohomology ring structure `H^*(X, ℤ/n)` and why `n = 2` is distinguished by
parity).

1. Graded-commutativity (`a * b = (-1)^(deg a * deg b) • (b * a)`): for any
   `ℕ`-graded ring `R` (modeled by a degree function `deg` on elements obeying
   the Koszul sign rule):
   - If `x` has odd degree (`Odd d`), then `2 • (x * x) = 0`.
   - Hence if `2` is non-zero-divisor on `R` (`∀ r, 2 • r = 0 → r = 0`, e.g.,
     `R` is a `ZMod n`-algebra for odd `n` or a `ℚ`-algebra!), then `x * x = 0`!
2. Mod `2` collapse: in any `ZMod 2`-algebra, `(-1 : ZMod 2) ^ k = 1` for every
   `k : ℕ`, so the Koszul sign rule collapses to ordinary commutativity
   `a * b = b * a` (no `x² = 0` forced in odd degrees!).
3. Odd `n` regularity: for every odd `n : ℕ` and `r : ZMod n`,
   `(2 : ZMod n) * r = 0 → r = 0`.

What is not formalized: computing the étale cohomology ring `H^*(E, ℤ/2)` of an
elliptic curve over `ℚ_p` or its Galois action.

Credit: @yhay81
-/

namespace OMA.S_mo_126309

theorem main : (∀ (R : Type) [Ring R] (x : R) (d : ℕ), Odd d → x * x = ((-1 : ℤ) ^ (d * d)) • (x * x) → (2 : ℕ) • (x * x) = 0 ∧ ((∀ r : R, (2 : ℕ) • r = 0 → r = 0) → x * x = 0)) ∧ (∀ k : ℕ, (-1 : ZMod 2) ^ k = 1) ∧ (∀ n : ℕ, Odd n → ∀ r : ZMod n, (2 : ZMod n) * r = 0 → r = 0) := by sorry

end OMA.S_mo_126309

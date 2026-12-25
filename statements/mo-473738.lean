import Mathlib

/-!
# Global Product Formula and Ultrametric Valuation Across All Places of Q

Source: https://mathoverflow.net/q/473738 (question body and comments).

The question asks whether there is a global analogue of the Fargues-Fontaine
curve whose residue fields correspond to all completions `ℂ_∞` and `ℂ_p` of `ℚ`
(with comments discussing `Spec(ℤ)` and the collection of all places).

We formalize the exact global compatibility law linking the archimedean place
`∞` and all non-archimedean `p`-adic places of `ℚ` (Artin-Whaples product
formula and restricted-product integrality):
1. Restricted product / almost-everywhere unit valuation: for every nonzero
   `q : ℚ` and every prime `p` not dividing `q.num.natAbs * q.den`, we have
   `padicValRat p q = 0` and `(p : ℝ) ^ (-padicValRat p q) = 1`.
2. Global product formula across `∞` and all primes `p`: for every nonzero
   `q : ℚ`,
   `|(q : ℝ)| * ∏ p ∈ (q.num.natAbs * q.den).primeFactors, (p : ℝ) ^ (-padicValRat p q) = 1`.
3. Non-archimedean ultrametric inequality at every prime `p`: for all `x, y : ℚ`
   with `x + y ≠ 0` and `x ≠ 0` and `y ≠ 0`,
   `min (padicValRat p x) (padicValRat p y) ≤ padicValRat p (x + y)`.

Not stated: Fargues-Fontaine curves, Scholze's analytic stacks / diamonds,
`Spec(ℤ)` shtukas, and global Langlands correspondence over `ℚ`.

Credit: @yhay81
-/

namespace OMA.S_mo_473738

theorem main : (∀ (q : ℚ) (p : ℕ), q ≠ 0 → p.Prime → ¬ p ∣ q.num.natAbs * q.den → padicValRat p q = 0 ∧ (p : ℝ) ^ (-(padicValRat p q : ℤ)) = 1) ∧ (∀ q : ℚ, q ≠ 0 → |(q : ℝ)| * (∏ p ∈ (q.num.natAbs * q.den).primeFactors, (p : ℝ) ^ (-(padicValRat p q : ℤ))) = 1) ∧ (∀ (p : ℕ) [Fact p.Prime] (x y : ℚ), x ≠ 0 → y ≠ 0 → x + y ≠ 0 → min (padicValRat p x) (padicValRat p y) ≤ padicValRat p (x + y)) := by sorry

end OMA.S_mo_473738

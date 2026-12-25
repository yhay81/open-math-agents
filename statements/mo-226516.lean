import Mathlib

/-!
# Möller's Cyclic Covers `y^d = x(x-1)(x-t)` and `dim M_g` vs `dim A_g`

Source: https://mathoverflow.net/questions/226516 (question body on Möller's two
Shimura–Teichmüller curves `y⁴ = x(x-1)(x-t)` in `M₃` and `y⁶ = x(x-1)(x-t)` in
`M₄`, contrasting `M_g` with `A_g`).

1. Riemann–Hurwitz genus of the cyclic degree-`d` cover `y^d = x(x-1)(x-t)` over
   `ℙ¹` (for `d ≥ 1`): over `0, 1, t` the ramification index is `d`, and over `∞`
   there are `gcd(3, d)` points each of ramification index `d / gcd(3, d)`, so
   `2g = 2(1 - d) + 3(d - 1) + (d - gcd(3, d)) = 2d - 1 - gcd(3, d)`.
   - `2d - 1 - gcd(3, d)` is always even (for `d ≥ 1`).
   - Möller's two curves: `d = 4` gives `g = 3` (`M₃`), `d = 6` gives `g = 4` (`M₄`).
2. Moduli dimension gap (`M_g` vs `A_g`): for every `g ≥ 2`,
   `3g - 3 ≤ g(g + 1) / 2` (in `ℤ`: `2 * (3g - 3) ≤ g * (g + 1)`), with equality
   iff `g = 2 ∨ g = 3`, and strict inequality for all `g ≥ 4` (with codimension
   `(g - 2)(g - 3) / 2`).

What is not formalized: classifying all Shimura–Teichmüller curves in `M_g` or
`A_g` (Möller's and Wright's theorems).

Credit: @yhay81
-/

namespace OMA.S_mo_226516

theorem main : (∀ d : ℕ, 1 ≤ d → ∃ g : ℕ, 2 * g = 2 * d - 1 - Nat.gcd 3 d) ∧ (2 * 4 - 1 - Nat.gcd 3 4 = 2 * 3 ∧ 2 * 6 - 1 - Nat.gcd 3 6 = 2 * 4) ∧ (∀ g : ℕ, 2 ≤ g → 2 * (3 * g - 3) ≤ g * (g + 1) ∧ (2 * (3 * g - 3) = g * (g + 1) ↔ g = 2 ∨ g = 3) ∧ (4 ≤ g → 2 * (3 * g - 3) < g * (g + 1) ∧ g * (g + 1) - 2 * (3 * g - 3) = (g - 2) * (g - 3))) := by sorry

end OMA.S_mo_226516

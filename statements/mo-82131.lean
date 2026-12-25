import Mathlib

/-!
# Orbifold Euler Characteristic of `ℳ_{1,1}` and `Pic(ℳ_{1,1}) ≅ ℤ/12ℤ`

Source: https://mathoverflow.net/questions/82131 (question body noting
`Pic(ℳ_{1,1}) = ℤ/12ℤ` and asking about smooth proper stacks `[X/G]` over `ℤ`
with negative Euler characteristic).

1. Orbifold Euler characteristic formula for `ℳ_{1,1}`:
   - For the coarse moduli curve `ℙ¹` (`g = 0`, `1` cusp, elliptic points of
     orders `2` and `3`), the orbifold Euler characteristic of `[ℍ / PSL₂(ℤ)]`
     is `2 - 2*0 - 1 - (1 - 1/2) - (1 - 1/3) = -1/6`.
   - Dividing by the generic stabilizer `|Z(SL₂(ℤ))| = |{±I}| = 2` gives
     `χ_orb(ℳ_{1,1}) = -1/12 = -1/12` (matching `ζ(-1) = -B₂/2 = -1/12`!).
2. Weight arithmetic of `Pic(ℳ_{1,1}) ≅ ℤ/12ℤ`:
   - `E₄` (weight `4`) and `E₆` (weight `6`) satisfy `lcm(4, 6) = 12` (the
     weight of the nowhere-vanishing discriminant `Δ = (E₄³ - E₆²)/1728`!),
     `gcd(4, 6) = 2`, and `3 * 4 = 2 * 6 = 12`.
   - `Fintype.card (ZMod 12) = 12` and `Nat.totient 12 = 4`.
3. Quotient stack `[X/G]` Euler characteristic: for `g ≥ 2` and `|G| ≥ 1`,
   `(2 - 2 * g : ℚ) / |G| < 0`.

What is not formalized: classifying smooth proper stacks over `ℤ` with generic
fiber `[X/G]` or proving Mumford's theorem `Pic(ℳ_{1,1}) ≅ ℤ/12ℤ`.

Credit: @yhay81
-/

namespace OMA.S_mo_82131

theorem main : (((2 : ℚ) - 2 * 0 - 1 - (1 - 1 / 2) - (1 - 1 / 3)) = -1 / 6 ∧ (-1 / 6 : ℚ) / 2 = -1 / 12 ∧ -bernoulli 2 / 2 = (-1 / 12 : ℚ)) ∧ (Nat.lcm 4 6 = 12 ∧ Nat.gcd 4 6 = 2 ∧ 3 * 4 = 12 ∧ 2 * 6 = 12 ∧ Fintype.card (ZMod 12) = 12 ∧ Nat.totient 12 = 4) ∧ (∀ (g n : ℕ), 2 ≤ g → 1 ≤ n → ((2 : ℚ) - 2 * g) / n < 0) := by sorry

end OMA.S_mo_82131

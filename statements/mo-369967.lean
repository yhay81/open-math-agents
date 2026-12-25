import Mathlib

/-!
# Harris–Mumford Canonical Slope Threshold: `s(BN) < 13 / 2 ↔ g ≥ 24`

Source: https://mathoverflow.net/questions/369967 (question body recalling
Harris–Mumford and Eisenbud–Harris: `M̄_g` is of general type for `g ≥ 24`,
via `K_{M̄_g} = 13 λ - 2 δ₀ - ...` having slope `13 / 2`).

1. Brill–Noether divisor slope threshold: define `sBN g := 6 + 12 / (g + 1 : ℚ)`.
   For every `g : ℕ` (`2 ≤ g`):
   - `sBN g < 13 / 2 ↔ 24 ≤ g` (exact Eisenbud–Harris threshold!).
   - `sBN g = 13 / 2 ↔ g = 23` (exact canonical boundary!).
   - For Harris–Mumford's original odd genera `g ≥ 25`, `sBN g < 13 / 2`, and
     at `g = 25`, `sBN 25 = 84 / 13 < 13 / 2` (`168 < 169`)!
2. Canonical decomposition positivity: writing `K = 13 λ - 2 δ`, if an effective
   divisor has class `a λ - b δ` (`0 < b`, slope `a / b < 13 / 2`), then
   `K = (13 - 2 * a / b) λ + (2 / b) * (a λ - b δ)` has strictly positive
   `λ`-coefficient `13 - 2 * a / b > 0`!

What is not formalized: extending pluricanonical forms across singularities of
the coarse moduli space `M̄_g` or constructing the Brill–Noether divisor.

Credit: @yhay81
-/

namespace OMA.S_mo_369967

theorem main : (∀ g : ℕ, 2 ≤ g → let sBN : ℚ := 6 + 12 / ((g : ℚ) + 1); (sBN < 13 / 2 ↔ 24 ≤ g) ∧ (sBN = 13 / 2 ↔ g = 23)) ∧ (6 + (12 : ℚ) / (25 + 1) = 84 / 13 ∧ (84 : ℚ) / 13 < 13 / 2) ∧ (∀ a b : ℚ, 0 < b → (a / b < 13 / 2 ↔ 0 < 13 - 2 * (a / b)) ∧ (13 - 2 * (a / b)) + (2 / b) * a = 13) := by sorry

end OMA.S_mo_369967

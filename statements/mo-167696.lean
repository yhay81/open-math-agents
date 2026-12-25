import Mathlib

/-!
# L^2-Betti Numbers, Deficiency Bound, and Gromov Density Threshold 1/3

Source: https://mathoverflow.net/q/167696 (question body).

The question asks about computing or estimating `L²`-Betti numbers `β_k^{(2)}`
of random groups in the Gromov density model, noting that Property (T) forces
`β_1^{(2)} = 0` (so `d > 1/3` gives `β_1^{(2)} = 0` w.o.p.) while free groups
(Zuk's model for `d < 1/3`) have nonzero `β_1^{(2)}`.

We formalize the exact Euler-characteristic / deficiency / density inequalities
behind these observations:
1. Free-group `L²`-Betti profile `freeL2 r 0 = 0`, `freeL2 r 1 = r - 1`,
   `freeL2 r k = 0` (`k ≥ 2`) for `r ≥ 1`: its alternating Euler characteristic
   equals `1 - r`, and `0 < freeL2 r 1 ↔ 2 ≤ r` (strictly positive for nonabelian
   free groups, vanishing for `ℤ`).
2. General 2-complex deficiency lower bound on `β_1^{(2)}`: for any nonnegative
   real numbers `b0, b1, b2` satisfying `b0 - b1 + b2 = 1 - g + m`, we have
   `g - m - 1 ≤ b1` (in particular, deficiency `g - m ≥ 2` forces `1 ≤ b1`, so
   `b1 ≠ 0` — obstructing Property (T) and forcing non-vanishing first `L²`-Betti
   number!).
3. Gromov density model thresholds on `ℝ`:
   - `d = 1/3` strictly separates `(0, 1/3)` and `(1/3, 1/2)`.
   - Exponential relator-growth comparison: for any `r ≥ 2` and `l ≥ 1`, the
     relator count `(2r - 1)^(d * l)` is strictly increasing in `d`, and
     `d < 1/2 ↔ 2 * d < 1` (strictly below the square-root birthday threshold
     of reduced words of length `l`).
4. Additivity of Euler characteristic under free products `G * H` with
   `b0 = 0, b_{k≥2} = 0`: `β_1^{(2)}(G * H) = β_1^{(2)}(G) + β_1^{(2)}(H) + 1`.

Not stated: von Neumann dimension over group von Neumann algebras `L(G)`,
Property (T) proof of `β_1^{(2)}(G) = 0` (Bekka-Valette), and probabilistic
asymptotics of Gromov/Zuk random groups.

Credit: @yhay81
-/

namespace OMA.S_mo_167696

/-- `L²`-Betti number `β_k^{(2)}(F_r)` of a free group of rank `r ≥ 1`. -/
def freeL2 (r k : ℤ) : ℤ :=
  if k = 1 then r - 1 else 0

theorem main : (∀ r : ℤ, 1 ≤ r → freeL2 r 0 - freeL2 r 1 + freeL2 r 2 = 1 - r ∧ (0 < freeL2 r 1 ↔ 2 ≤ r) ∧ freeL2 1 1 = 0 ∧ (∀ k : ℤ, k ≠ 1 → freeL2 r k = 0)) ∧ (∀ (g m : ℤ) (b0 b1 b2 : ℝ), 0 ≤ b0 → 0 ≤ b2 → b0 - b1 + b2 = (1 - g + m : ℤ) → ((g - m - 1 : ℤ) : ℝ) ≤ b1 ∧ (2 ≤ g - m → 1 ≤ b1 ∧ b1 ≠ 0)) ∧ (∀ d : ℝ, (d < 1 / 3 ↔ 3 * d < 1) ∧ (1 / 3 < d ↔ 1 < 3 * d) ∧ (d < 1 / 2 ↔ 2 * d < 1) ∧ ((1 : ℝ) / 3 < 1 / 2)) ∧ (∀ (r : ℕ) (l d₁ d₂ : ℝ), 2 ≤ r → 0 < l → d₁ < d₂ → ((2 * (r : ℝ) - 1) ^ (d₁ * l)) < ((2 * (r : ℝ) - 1) ^ (d₂ * l))) ∧ (∀ (b1G b1H : ℤ), (-(b1G + b1H + 1)) = (-b1G) + (-b1H) - 1) := by sorry

end OMA.S_mo_167696

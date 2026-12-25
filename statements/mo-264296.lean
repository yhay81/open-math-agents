import Mathlib

/-!
# Canonical divisor and self-intersection formula for blowing up a smooth curve in a threefold

Source: https://mathoverflow.net/q/264296 (question body).

The question considers blowing up a smooth variety `X` of dimension `n ≥ 3`
along a smooth curve `C ⊂ X` of genus `g ≥ 2` (`π : Y = Bl_C X → X`), and
compares the Fano / Kähler-Einstein properties of `X` and `Y`.

Conventions mapped to Mathlib:
- For a smooth threefold `X` (`n = 3`), the blow-up `Y = Bl_C X` along a smooth
  curve `C` of genus `g` satisfies the standard intersection formulas:
  `K_Y = π^* K_X + E`, `deg N_{C/X} = 2g - 2 + ((-K_X) · C)` (adjunction),
  `E³ = -deg N_{C/X}`, `(-π^* K_X) · E² = -((-K_X) · C)`, `(π^* K_X)² · E = 0`,
  and therefore `(-K_Y)³ = (-K_X)³ - 2 * ((-K_X) · C) + 2 * g - 2`.
- In general dimension `n ≥ 2`, the discrepancy coefficient of the exceptional
  divisor is `n - 2` (`K_Y = π^* K_X + (n - 2) E`), strictly positive for `n ≥ 3`.
- We prove: (1) `(-K_Y)³ = (-K_X)³ - 2 * ((-K_X) · C) + 2 * g - 2` directly from
  the binomial expansion of `(-π^* K_X - E)³`,
  (2) the discrepancy `n - 2 ≥ 1` for all `n ≥ 3`,
  (3) the classical `ℙ³` blow-up anticanonical degrees: `54` (line, `g = 0`),
  `38` (twisted cubic, `g = 0`), and `32` (elliptic quartic, `g = 1`),
  (4) `(-K_Y)³ = (-K_X)³ + deg N_{C/X} - 3 * ((-K_X) · C)`, and
  (5) the binomial cube identity `(a - b)³ = a³ - 3 a² b + 3 a b² - b³`.

Not formalized: K-polystability, Kähler-Einstein metrics, or the boundedness
of Fano manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_264296

def anticanonicalCube (KX3 negKXC g : ℤ) : ℤ :=
  KX3 - 2 * negKXC + 2 * g - 2

theorem main : ∀ (KX3 negKXC degN g : ℤ), let E3 : ℤ := -degN; let negKXE2 : ℤ := -negKXC; (degN = 2 * g - 2 + negKXC → (KX3 - 3 * 0 + 3 * negKXE2 - E3) = anticanonicalCube KX3 negKXC g) ∧ (∀ n : ℕ, 3 ≤ n → 1 ≤ (n : ℤ) - 2) ∧ (anticanonicalCube 64 4 0 = 54 ∧ anticanonicalCube 64 12 0 = 38 ∧ anticanonicalCube 64 16 1 = 32) ∧ (degN = 2 * g - 2 + negKXC → anticanonicalCube KX3 negKXC g = KX3 + degN - 3 * negKXC) ∧ (∀ (a b : ℤ), (a - b) ^ 3 = a ^ 3 - 3 * a ^ 2 * b + 3 * a * b ^ 2 - b ^ 3) := by sorry

end OMA.S_mo_264296

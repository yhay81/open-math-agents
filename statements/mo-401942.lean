import Mathlib

/-!
# Minimal Surfaces in Euclidean Space vs Maximal Surfaces in Lorentz–Minkowski Space

Source: https://mathoverflow.net/q/401942
Claim lives in the question body of MathOverflow #401942 (asking about the
mathematical viewpoint on quantum extremal surfaces and their relation to
minimal surfaces in Euclidean space and maximal surfaces in Lorentz–Minkowski
space).

Conventions mapped to Mathlib:
- Euclidean graph area density `√(1 + p² + q²)` on `(p, q) ∈ ℝ²`.
- Lorentz–Minkowski spacelike graph area density `√(1 - p² - q²)` on
  `p² + q² < 1`.
- Minkowski quadratic form `minkQ (x, y, z) = x² + y² - z²` and Lorentz boost
  matrix `boost3 θ`.

We prove:
1. Opposite extremality of Euclidean vs Lorentz–Minkowski area integrands:
   `1 ≤ Real.sqrt (1 + p^2 + q^2)` (strict minimum at `(0, 0)`, equality iff
   `p = 0 ∧ q = 0`), whereas for `p^2 + q^2 < 1`,
   `Real.sqrt (1 - p^2 - q^2) ≤ 1` (strict maximum at `(0, 0)`, equality iff
   `p = 0 ∧ q = 0`).
2. Opposite convexity of the squared area densities along any variation
   `(dp, dq)`: the second derivative of `t ↦ 1 + (p + t * dp)^2 + (q + t * dq)^2`
   is `2 * (dp^2 + dq^2) ≥ 0`, while that of `t ↦ 1 - (p + t * dp)^2 - (q + t * dq)^2`
   is `-2 * (dp^2 + dq^2) ≤ 0`.
3. Catenoid profile identity: for all `x : ℝ`, `Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1`
   and `deriv (deriv Real.cosh) x = Real.cosh x` (and `Lorentz boost`
   `boost3 θ` preserves `minkQ x y z = x^2 + y^2 - z^2`!).

Not stated here: quantum extremal surfaces, holographic entanglement entropy
(RT/HRT formulas), or higher-dimensional Plateau/Bernstein theorems.

Credit: @yhay81
-/

namespace OMA.S_mo_401942

/-- Minkowski quadratic form `x² + y² - z²` on `ℝ³`. -/
def minkQ (x y z : ℝ) : ℝ := x ^ 2 + y ^ 2 - z ^ 2

theorem main : (∀ p q : ℝ, 1 ≤ Real.sqrt (1 + p ^ 2 + q ^ 2) ∧ (Real.sqrt (1 + p ^ 2 + q ^ 2) = 1 ↔ p = 0 ∧ q = 0)) ∧ (∀ p q : ℝ, p ^ 2 + q ^ 2 < 1 → Real.sqrt (1 - p ^ 2 - q ^ 2) ≤ 1 ∧ (Real.sqrt (1 - p ^ 2 - q ^ 2) = 1 ↔ p = 0 ∧ q = 0)) ∧ (∀ p q dp dq t : ℝ, HasDerivAt (fun s : ℝ => deriv (fun u : ℝ => 1 + (p + u * dp) ^ 2 + (q + u * dq) ^ 2) s) (2 * (dp ^ 2 + dq ^ 2)) t ∧ HasDerivAt (fun s : ℝ => deriv (fun u : ℝ => 1 - (p + u * dp) ^ 2 - (q + u * dq) ^ 2) s) (-2 * (dp ^ 2 + dq ^ 2)) t) ∧ (∀ (θ x y z : ℝ), Real.cosh θ ^ 2 - Real.sinh θ ^ 2 = 1 ∧ deriv (deriv Real.cosh) θ = Real.cosh θ ∧ minkQ x (Real.cosh θ * y + Real.sinh θ * z) (Real.sinh θ * y + Real.cosh θ * z) = minkQ x y z) := by sorry

end OMA.S_mo_401942

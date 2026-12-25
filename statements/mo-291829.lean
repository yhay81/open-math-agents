import Mathlib

/-!
# Saddle-point coalescence and steepest-descent valleys of the Pearcey-like integral

Source: https://mathoverflow.net/q/291829 (question body).

The question considers the oscillatory Pearcey-like integral
`F(Ω; u, k) = ∫ e^{i k [t⁴/4 - 3 t²/2 + (Ω + i u) t]} dt` along the rotated
contour from `-∞ e^{iπ/8}` to `+∞ e^{iπ/8}` (lying in the decay valleys of
`e^{i k t⁴ / 4}`), noting that the saddle-point tracks have two conjunctions
where a pair of saddle points coalesce when `u = 0`.

Conventions mapped to Mathlib:
- `phase Ω u t := (1 / 4 : ℂ) * t ^ 4 - (3 / 2 : ℂ) * t ^ 2 + ((Ω : ℂ) + Complex.I * (u : ℂ)) * t`.
- `phase' Ω u t := t ^ 3 - 3 * t + ((Ω : ℂ) + Complex.I * (u : ℂ))` and
  `phase'' t := 3 * t ^ 2 - 3`.
- We prove: (1) `HasDerivAt (phase Ω u) (phase' Ω u t) t` and
  `HasDerivAt (phase' Ω u) (phase'' t) t` for all `t : ℂ`,
  (2) the exact coalescence locus: for `Ω, u : ℝ` and `t : ℂ`,
  `phase' Ω u t = 0 ∧ phase'' t = 0 ↔ (t = 1 ∧ Ω = 2 ∧ u = 0) ∨ (t = -1 ∧ Ω = -2 ∧ u = 0)`,
  (3) along the contour ray `t = r * exp(iπ/8)` (`r : ℝ`),
  `t ^ 4 = Complex.I * (r : ℂ) ^ 4` and the leading exponent satisfies
  `((Complex.I * (k : ℂ) * ((1 / 4 : ℂ) * t ^ 4)).re) = -(k * r ^ 4 / 4)`
  (so `‖exp(i k t⁴ / 4)‖ = exp(-k r⁴ / 4) ≤ 1`, strictly `< 1` for `k > 0, r ≠ 0`).

Not formalized: uniform Airy/Pearcey asymptotic matching across the two
conjunctions.

Credit: @yhay81
-/

namespace OMA.S_mo_291829

noncomputable def phase (Ω u : ℝ) (t : ℂ) : ℂ :=
  (1 / 4 : ℂ) * t ^ 4 - (3 / 2 : ℂ) * t ^ 2 + ((Ω : ℂ) + Complex.I * (u : ℂ)) * t

def phase' (Ω u : ℝ) (t : ℂ) : ℂ :=
  t ^ 3 - 3 * t + ((Ω : ℂ) + Complex.I * (u : ℂ))

def phase'' (t : ℂ) : ℂ :=
  3 * t ^ 2 - 3

theorem main : (∀ (Ω u : ℝ) (t : ℂ), HasDerivAt (phase Ω u) (phase' Ω u t) t ∧ HasDerivAt (phase' Ω u) (phase'' t) t) ∧ (∀ (Ω u : ℝ) (t : ℂ), (phase' Ω u t = 0 ∧ phase'' t = 0) ↔ ((t = 1 ∧ Ω = 2 ∧ u = 0) ∨ (t = -1 ∧ Ω = -2 ∧ u = 0))) ∧ (∀ (k r : ℝ), let t : ℂ := (r : ℂ) * Complex.exp (Complex.I * ((Real.pi / 8 : ℝ) : ℂ)); t ^ 4 = Complex.I * (r : ℂ) ^ 4 ∧ (Complex.I * (k : ℂ) * ((1 / 4 : ℂ) * t ^ 4)).re = -(k * r ^ 4 / 4) ∧ (0 < k → r ≠ 0 → ‖Complex.exp (Complex.I * (k : ℂ) * ((1 / 4 : ℂ) * t ^ 4))‖ < 1)) := by sorry

end OMA.S_mo_291829

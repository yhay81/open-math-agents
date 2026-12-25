import Mathlib

/-!
# Hilbert polynomials of degree-d surfaces in ℙ³ and complete-intersection curves X_d ∩ X_e

Source: https://mathoverflow.net/q/97652 (question body).

The question considers the Hilbert flag scheme `Hilb_{P₁, P₂}` parametrizing
curves `C` with Hilbert polynomial `P₁` contained in a degree-`d` surface `X`
in `ℙ³` with Hilbert polynomial `P₂`.

Conventions mapped to Mathlib:
- Over `ℚ`, the Hilbert polynomial of `ℙ³` is
  `hilbP3 t := (t + 3) * (t + 2) * (t + 1) / 6`,
  and the Hilbert polynomial of a degree-`d` surface `X_d ⊂ ℙ³` is
  `hilbSurf d t := hilbP3 t - hilbP3 (t - d)`.
- The Hilbert polynomial of a complete-intersection curve `C = X_d ∩ X_e` is
  `hilbCI d e t := hilbSurf d t - hilbSurf d (t - e)`.
- We prove:
  (1) exact expansion: `hilbSurf d t = (d / 2) * t ^ 2 + (d * (4 - d) / 2) * t + (d * (d ^ 2 - 6 * d + 11) / 6)`,
  (2) arithmetic genus of `X_d`: `hilbSurf d 0 - 1 = (d - 1) * (d - 2) * (d - 3) / 6`
      (vanishing for `d = 1, 2, 3` and equal to `1` for a quartic K3 surface `d = 4`),
  (3) exact linear form of `hilbCI d e t = d * e * t + (1 - pa)`, where the
      arithmetic genus `pa := 1 + d * e * (d + e - 4) / 2` satisfies
      `2 * pa - 2 = d * e * (d + e - 4)` (adjunction formula for `C = X_d ∩ X_e`),
  and (4) symmetry `hilbCI d e t = hilbCI e d t`.

Not formalized: smoothness criteria in irreducible components of the image of
`Hilb_{P₁, P₂} → Hilb_{P₁}`.

Credit: @yhay81
-/

namespace OMA.S_mo_97652

def hilbP3 (t : ℚ) : ℚ := (t + 3) * (t + 2) * (t + 1) / 6

def hilbSurf (d t : ℚ) : ℚ := hilbP3 t - hilbP3 (t - d)

def hilbCI (d e t : ℚ) : ℚ := hilbSurf d t - hilbSurf d (t - e)

theorem main : (∀ d t : ℚ, hilbSurf d t = d / 2 * t ^ 2 + d * (4 - d) / 2 * t + d * (d ^ 2 - 6 * d + 11) / 6) ∧ (∀ d : ℚ, hilbSurf d 0 - 1 = (d - 1) * (d - 2) * (d - 3) / 6) ∧ (hilbSurf 1 0 - 1 = 0 ∧ hilbSurf 2 0 - 1 = 0 ∧ hilbSurf 3 0 - 1 = 0 ∧ hilbSurf 4 0 - 1 = 1) ∧ (∀ d e t : ℚ, let pa : ℚ := 1 + d * e * (d + e - 4) / 2; hilbCI d e t = d * e * t + (1 - pa) ∧ 2 * pa - 2 = d * e * (d + e - 4) ∧ hilbCI d e t = hilbCI e d t) := by sorry

end OMA.S_mo_97652

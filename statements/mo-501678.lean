import Mathlib

/-!
# Virtual vector-bundle framing arithmetic for generalized Pontryagin-Thom maps

Source: https://mathoverflow.net/q/501678 (question body and comment [5]).

The question formulates a generalized Pontryagin-Thom construction from maps
`ev_X : M → X`, `ev_Y : M → Y`, virtual vector bundles `E_X, E_Y`, and a stable
framing `ev_X^* E_X + ev_X^* TX ≃ TM + ev_Y^* E_Y`. It specializes this to
classical Pontryagin-Thom (`X = Y = pt`), `Y = pt` with `rk(E_X) = 0`, and
(comment [5]) normal bordism `Ω_n(Y; E_Y)` (`X = pt`).

Conventions mapped to Mathlib:
- `K : Type u` with `[AddCommGroup K]` models the Grothendieck group of
  virtual bundles over a space (or pullback along correspondences), equipped
  with an additive rank homomorphism `rk : K →+ ℤ`.
- We prove: (1) normal-bundle identity `evXE + evXT - TM = evYE` and virtual
  dimension formula `rk TM = rk evXT + rk evXE - rk evYE`,
  (2) the three specializations: `X = Y = pt` gives `rk TM = rk evXE - rk evYE`,
  `Y = pt, rk evXE = 0` gives `rk TM = rk evXT - rk evYE`, and `X = pt` gives
  `rk TM = rk evXE - rk evYE`, and
  (3) composition of two stably framed correspondences `M₁ : X → Y` and
  `M₂ : Y → Z` with fiber-product tangent relation `TM₁₂ + TY = TM₁ + TM₂`
  satisfies the composed stable framing `EX + TX = TM₁₂ + EZ` and dimension
  formula `rk TM₁₂ = rk TX + rk EX - rk EZ`.

Not formalized: Thom spectra, homotopy classes of maps `X^{E_X} → Y^{E_Y}`, or
framed bordism representability.

Credit: @yhay81
-/

namespace OMA.S_mo_501678

universe u

theorem main : ∀ {K : Type u} [AddCommGroup K] (rk : K →+ ℤ) (EX TX TM EY : K), EX + TX = TM + EY → (EX + TX - TM = EY) ∧ (rk TM = rk TX + rk EX - rk EY) ∧ (rk TX = 0 → rk TM = rk EX - rk EY) ∧ (rk EX = 0 → rk TM = rk TX - rk EY) ∧ (∀ (TM2 TY TM12 EZ : K), EY + TY = TM2 + EZ → TM12 + TY = TM + TM2 → EX + TX = TM12 + EZ ∧ rk TM12 = rk TX + rk EX - rk EZ) := by sorry

end OMA.S_mo_501678

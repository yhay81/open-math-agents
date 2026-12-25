import Mathlib

/-!
# Convergence annulus |z₂| > 1 > |z₁| > 0, pole avoidance, and expansion series for intertwining operators

Source: https://mathoverflow.net/q/374057 (question body).

For vertex-algebra intertwining operators, the question considers compositions
converging on the domain `|z₂| > 1 > |z₁| > 0` and specifically fixes
`z₁ = 1/2` and `z₂ = 3/2`.

Conventions mapped to Mathlib:
- Define `inAnnulus (z₁ z₂ : ℂ) : Prop := 0 < ‖z₁‖ ∧ ‖z₁‖ < 1 ∧ 1 < ‖z₂‖`.
- We prove:
  (1) `inAnnulus (1 / 2) (3 / 2)`,
  (2) for every `(z₁, z₂)` with `inAnnulus z₁ z₂`, all five punctures/diagonals
      are avoided (`z₁ ≠ 0`, `z₂ ≠ 0`, `z₁ ≠ 1`, `z₂ ≠ 1`, `z₁ ≠ z₂`),
  (3) `‖z₁ / z₂‖ < 1`, and the Laurent expansion series `∑' n : ℕ, (z₁ / z₂) ^ n`
      converges to `(1 - z₁ / z₂)⁻¹ = z₂ / (z₂ - z₁)` (with `HasSum`),
  (4) at `(z₁, z₂) = (1 / 2, 3 / 2)`, `HasSum (fun n : ℕ ↦ ((1 / 3 : ℂ) ^ n)) (3 / 2 : ℂ)`,
  and (5) inversion symmetry: `0 < ‖z‖ ∧ ‖z‖ < 1 ↔ 1 < ‖z⁻¹‖`.

Not formalized: vertex algebras, `P(z)`-tensor products, or braiding
isomorphisms in `Rep(V)`.

Credit: @yhay81
-/

namespace OMA.S_mo_374057

def inAnnulus (z₁ z₂ : ℂ) : Prop :=
  0 < ‖z₁‖ ∧ ‖z₁‖ < 1 ∧ 1 < ‖z₂‖

theorem main : inAnnulus (1 / 2 : ℂ) (3 / 2 : ℂ) ∧ (∀ z₁ z₂ : ℂ, inAnnulus z₁ z₂ → z₁ ≠ 0 ∧ z₂ ≠ 0 ∧ z₁ ≠ 1 ∧ z₂ ≠ 1 ∧ z₁ ≠ z₂ ∧ ‖z₁ / z₂‖ < 1 ∧ HasSum (fun n : ℕ ↦ (z₁ / z₂) ^ n) (z₂ / (z₂ - z₁))) ∧ HasSum (fun n : ℕ ↦ (1 / 3 : ℂ) ^ n) (3 / 2 : ℂ) ∧ (∀ z : ℂ, (0 < ‖z‖ ∧ ‖z‖ < 1) ↔ 1 < ‖z⁻¹‖) := by sorry

end OMA.S_mo_374057

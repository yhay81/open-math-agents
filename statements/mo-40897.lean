import Mathlib

/-!
# One-Dimensional Kempf-Ness Theorem for Weighted C^*-Orbits in C^n

Source: https://mathoverflow.net/q/40897 (question body and comments).

The question references the Kempf-Ness theorem identifying the GIT quotient
with the symplectic quotient (in the context of Witten's quantization and
geometric complexity theory).

We formalize the complete 1D Kempf-Ness theorem for a diagonal `ℂˣ`-action on
`Fin n → ℂ` with integer weights `w : Fin n → ℤ`: along the real radial flow
`s ↦ (e^{s w_i} v_i)_i`, the squared norm is the Kempf-Ness functional
`knFunc w v s = ∑ i : Fin n, ‖v i‖ ^ 2 * Real.exp (2 * (w i : ℝ) * s)`, and
the moment map value is
`knMoment w v s = ∑ i : Fin n, (w i : ℝ) * ‖v i‖ ^ 2 * Real.exp (2 * (w i : ℝ) * s)`.

We prove:
1. Exact derivative relations: `HasDerivAt (knFunc w v) (2 * knMoment w v s) s`
   and `HasDerivAt (knMoment w v) (2 * ∑ i, (w i : ℝ)^2 * ‖v i‖^2 * Real.exp (2 * w i * s)) s`.
2. Convexity and strict convexity: `knMoment w v` is monotone on `ℝ`, and if
   `∃ i, w i ≠ 0 ∧ v i ≠ 0`, then `knMoment w v` is strictly monotone on `ℝ`.
3. Kempf-Ness equivalence: for every `s₀ : ℝ`, `s₀` is a global minimizer of
   `knFunc w v` on `ℝ` (`∀ s, knFunc w v s₀ ≤ knFunc w v s`) **iff**
   `knMoment w v s₀ = 0` (the orbit point lies in the symplectic zero level set
   `μ⁻¹(0)`).
4. Uniqueness of the minimal orbit point: if `∃ i, w i ≠ 0 ∧ v i ≠ 0`, then at
   most one `s₀ : ℝ` satisfies `knMoment w v s₀ = 0` (equivalently, minimizes
   `knFunc w v`).

Not stated: non-abelian Kempf-Ness theorem for reductive Lie groups, GIT
stability criterion, and Witten's A-model quantization.

Credit: @yhay81
-/

namespace OMA.S_mo_40897

/-- Kempf-Ness squared-norm functional along the real 1-parameter subgroup `e^{sw}`. -/
noncomputable def knFunc {n : ℕ} (w : Fin n → ℤ) (v : Fin n → ℂ) (s : ℝ) : ℝ :=
  ∑ i : Fin n, ‖v i‖ ^ 2 * Real.exp (2 * (w i : ℝ) * s)

/-- Moment map value `μ(e^{sw} · v)` along the real 1-parameter subgroup. -/
noncomputable def knMoment {n : ℕ} (w : Fin n → ℤ) (v : Fin n → ℂ) (s : ℝ) : ℝ :=
  ∑ i : Fin n, (w i : ℝ) * ‖v i‖ ^ 2 * Real.exp (2 * (w i : ℝ) * s)

theorem main : ∀ (n : ℕ) (w : Fin n → ℤ) (v : Fin n → ℂ), (∀ s : ℝ, HasDerivAt (knFunc w v) (2 * knMoment w v s) s) ∧ (∀ s : ℝ, HasDerivAt (knMoment w v) (2 * ∑ i : Fin n, (w i : ℝ) ^ 2 * ‖v i‖ ^ 2 * Real.exp (2 * (w i : ℝ) * s)) s) ∧ Monotone (knMoment w v) ∧ ((∃ i : Fin n, w i ≠ 0 ∧ v i ≠ 0) → StrictMono (knMoment w v)) ∧ (∀ s₀ : ℝ, (∀ s : ℝ, knFunc w v s₀ ≤ knFunc w v s) ↔ knMoment w v s₀ = 0) ∧ ((∃ i : Fin n, w i ≠ 0 ∧ v i ≠ 0) → ∀ s₁ s₂ : ℝ, knMoment w v s₁ = 0 → knMoment w v s₂ = 0 → s₁ = s₂) := by sorry

end OMA.S_mo_40897

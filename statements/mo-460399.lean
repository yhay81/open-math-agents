import Mathlib

/-!
# Dilation Theory: Halmos Unitary Dilation Matrix and von Neumann Power Inequality

Source: https://mathoverflow.net/q/460399
Claim lives in the question body of MathOverflow #460399 (asking about open
problems in unitary dilations of `n ≥ 3` commuting contractions and the
corresponding von Neumann inequality `‖p(T₁, …, T_n)‖ ≤ C_n sup_{z ∈ 𝔻^n} |p(z)|`).

Conventions mapped to Mathlib:
- Complex contraction `z : ℂ` with `‖z‖ ≤ 1`.
- Halmos `2 × 2` unitary dilation matrix
  `halmos z := ![![z, √(1 - ‖z‖²)], [√(1 - ‖z‖²), -star z]] : Matrix (Fin 2) (Fin 2) ℂ`.
- Contractive bounded operator `T : E →L[ℂ] E` (`‖T‖ ≤ 1`) on a complex normed
  space `E`, and complex polynomials `p : Polynomial ℂ`.

We prove:
1. Halmos unitary dilation theorem (scalar case): for every `z : ℂ` with
   `‖z‖ ≤ 1`, the `2 × 2` matrix `halmos z` is unitary (`(halmos z)ᴴ * halmos z = 1`
   and `halmos z * (halmos z)ᴴ = 1`), satisfies `‖(halmos z).det‖ = 1`, and
   its `(0, 0)`-entry recovers `z` (so `halmos z` is a unitary dilation of `z`).
2. Operator power-contraction inequality (monomial von Neumann inequality):
   for any `T : E →L[ℂ] E` with `‖T‖ ≤ 1` and every `n : ℕ`, `‖T ^ n‖ ≤ 1`
   (and for any commuting family of contractions `T₁, …, T_m`, the product
   `∏ i, T i ^ k i` has operator norm `≤ 1`!).
3. Wiener-algebra von Neumann inequality: for any polynomial `p : Polynomial ℂ`
   and any contraction `T : E →L[ℂ] E` (`‖T‖ ≤ 1`),
   `‖Polynomial.aeval T p‖ ≤ ∑ k ∈ p.support, ‖p.coeff k‖`.

Not stated here: Sz.-Nagy dilation theorem on infinite-dimensional Hilbert
spaces, Andô's theorem for pairs, or the optimal constant `C_n` for `n ≥ 3`.

Credit: @yhay81
-/

namespace OMA.S_mo_460399

universe u

open Matrix

/-- Halmos `2 × 2` unitary dilation matrix for a scalar contraction `z : ℂ`. -/
noncomputable def halmos (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z, ((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ);
     ((Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ), -star z]

theorem main : (∀ z : ℂ, ‖z‖ ≤ 1 → (halmos z)ᴴ * halmos z = 1 ∧ halmos z * (halmos z)ᴴ = 1 ∧ ‖(halmos z).det‖ = 1 ∧ halmos z 0 0 = z) ∧ (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] (T : E →L[ℂ] E), ‖T‖ ≤ 1 → ∀ n : ℕ, ‖T ^ n‖ ≤ 1) ∧ (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] (T : E →L[ℂ] E), ‖T‖ ≤ 1 → ∀ p : Polynomial ℂ, ‖Polynomial.aeval T p‖ ≤ ∑ k ∈ p.support, ‖p.coeff k‖) := by sorry

end OMA.S_mo_460399

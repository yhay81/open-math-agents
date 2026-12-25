import Mathlib

/-!
# Explicit period integral representations for π and log n (Kontsevich-Zagier periods)

Source: https://mathoverflow.net/q/410182 (question body and comment [2]).

In discussing whether all Kontsevich-Zagier periods arise from smooth varieties
without relative normal-crossing divisors, the question highlights `π` (from
`𝔾_m` and the unit circle) and `log n` (from the relative chain `[1, n]`), and
comment [2] highlights `log 2` (Kontsevich-Zagier Problem 5).

Conventions mapped to Mathlib:
- Using `intervalIntegral.integral`, we prove the exact real period formulas:
  (1) `∫ x in (-1 : ℝ)..1, 2 / (1 + x ^ 2) = Real.pi`,
  (2) `∫ x in (0 : ℝ)..1, 1 / (1 + x) = Real.log 2`,
  (3) for every `n : ℕ` with `1 ≤ n`, `∫ x in (1 : ℝ)..(n : ℝ), 1 / x = Real.log n`,
  (4) additivity matching period-ring composition: for `1 ≤ m` and `1 ≤ n`,
      `(∫ x in (1 : ℝ)..(m : ℝ), 1 / x) + (∫ x in (1 : ℝ)..(n : ℝ), 1 / x) = ∫ x in (1 : ℝ)..((m * n : ℕ) : ℝ), 1 / x`,
  and (5) `0 < ∫ x in (0 : ℝ)..1, 1 / (1 + x)` and `0 < ∫ x in (-1 : ℝ)..1, 2 / (1 + x ^ 2)`.

Not formalized: the ring of formal periods or the open problem whether `log 2`
is a period of a smooth variety without boundary divisor `D`.

Credit: @yhay81
-/

namespace OMA.S_mo_410182

theorem main : (∫ x in (-1 : ℝ)..1, (2 : ℝ) / (1 + x ^ 2)) = Real.pi ∧ (∫ x in (0 : ℝ)..1, (1 : ℝ) / (1 + x)) = Real.log 2 ∧ (∀ n : ℕ, 1 ≤ n → (∫ x in (1 : ℝ)..(n : ℝ), (1 : ℝ) / x) = Real.log (n : ℝ)) ∧ (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → (∫ x in (1 : ℝ)..(m : ℝ), (1 : ℝ) / x) + (∫ x in (1 : ℝ)..(n : ℝ), (1 : ℝ) / x) = ∫ x in (1 : ℝ)..((m * n : ℕ) : ℝ), (1 : ℝ) / x) ∧ 0 < (∫ x in (0 : ℝ)..1, (1 : ℝ) / (1 + x)) ∧ 0 < (∫ x in (-1 : ℝ)..1, (2 : ℝ) / (1 + x ^ 2)) := by sorry

end OMA.S_mo_410182

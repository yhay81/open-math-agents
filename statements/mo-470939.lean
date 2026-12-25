import Mathlib

/-!
# Moment Log-Convexity Inequality and Hooley Third-Moment Exponent Arithmetic

Source: https://mathoverflow.net/questions/470939 (question body on the error
term `(x / Q)^{5/4}` vs. `(x / Q)^{3/4}` for Hooley's third moment of primes
in arithmetic progressions).

1. Log-convexity linking second and third moments: for any finite index set
   `S : Finset ℕ` and nonnegative weights `a : ℕ → ℝ` (`∀ i ∈ S, 0 ≤ a i`),
   `(∑ i ∈ S, a i ^ 2) ^ 2 ≤ (∑ i ∈ S, a i) * (∑ i ∈ S, a i ^ 3)`.
2. Hooley / Vaughan–Goldston RH exponent factorizations for `y > 0`:
   - `y ^ ((5 : ℝ) / 4) = y ^ ((3 : ℝ) / 2) * y ^ (-(1 : ℝ) / 4)` (a `1/4`-power
     saving over the main term `(x/Q)^{3/2}`!),
   - for `1 < y`, `y ^ ((3 : ℝ) / 4) < y ^ ((5 : ℝ) / 4) < y ^ ((3 : ℝ) / 2)`.

What is not formalized: optimality of the `(x / Q)^{5/4}` error term in Hooley's
third moment of primes in arithmetic progressions under RH.

Credit: @yhay81
-/

namespace OMA.S_mo_470939

theorem main : (∀ (S : Finset ℕ) (a : ℕ → ℝ), (∀ i ∈ S, 0 ≤ a i) → (∑ i ∈ S, a i ^ 2) ^ 2 ≤ (∑ i ∈ S, a i) * (∑ i ∈ S, a i ^ 3)) ∧ (∀ y : ℝ, 0 < y → y ^ ((5 : ℝ) / 4) = y ^ ((3 : ℝ) / 2) * y ^ (-(1 : ℝ) / 4)) ∧ (∀ y : ℝ, 1 < y → y ^ ((3 : ℝ) / 4) < y ^ ((5 : ℝ) / 4) ∧ y ^ ((5 : ℝ) / 4) < y ^ ((3 : ℝ) / 2)) := by sorry

end OMA.S_mo_470939

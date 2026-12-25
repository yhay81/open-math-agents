import Mathlib

/-!
# Kummer Confluent Hypergeometric Function `M(1, α + 1, z)` Special Values

Source: https://mathoverflow.net/questions/451151 (question body expressing
the Riemann–Liouville differintegral of `(s - 1) ζ(s)` via the Kummer
function `M(1, α + 1, -s log u)` for `α ≠ -1, -2, ...`).

Define the rising factorial (Pochhammer symbol)
`poch a n := ∏ k ∈ Finset.range n, (a + k)` in `ℂ`, so that
`M(1, α + 1, z) := ∑' n : ℕ, z ^ n / poch (α + 1) n`. Then:
1. Well-defined denominators: if `0 < α.re`, then `poch (α + 1) n ≠ 0` for
   all `n : ℕ`.
2. At `α = 0`: `M(1, 1, z) = Complex.exp z` for all `z : ℂ`.
3. At `α = 1`: `z * M(1, 2, z) = Complex.exp z - 1` for all `z : ℂ`.

What is not formalized: the Mellin–Barnes integral formula for fractional
differintegrals of `(s - 1) ζ(s)` or patterns in its zeros.

Credit: @yhay81
-/

namespace OMA.S_mo_451151

theorem main : let poch : ℂ → ℕ → ℂ := fun a n ↦ ∏ k ∈ Finset.range n, (a + (k : ℂ)); (∀ α : ℂ, 0 < α.re → ∀ n : ℕ, poch (α + 1) n ≠ 0) ∧ (∀ z : ℂ, ∑' n : ℕ, z ^ n / poch 1 n = Complex.exp z) ∧ (∀ z : ℂ, z * ∑' n : ℕ, z ^ n / poch 2 n = Complex.exp z - 1) := by sorry

end OMA.S_mo_451151

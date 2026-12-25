import Mathlib

/-!
# Moduli Space M̄_{g,n}: Stability, Dimensions, Boundary, and Harris-Mumford Slope

Source: https://mathoverflow.net/q/128476 (question body).

The question asks for the state of the art on the Kodaira dimension (and
rationality/unirationality) of the Deligne-Mumford moduli spaces `M̄_{g,n}` of
stable `n`-pointed genus-`g` curves.

We formalize the exact Deligne-Mumford dimension, boundary-codimension, and
Harris-Mumford canonical-divisor slope formulas:
1. Stability and dimension: `modDim g n = 3g - 3 + n` is nonnegative for all
   stable pairs (`g, n : ℕ`, `2 * g + n ≥ 3`), equals `0` iff `(g, n) = (0, 3)`,
   and equals `1` iff `(g, n) = (0, 4)` or `(g, n) = (1, 1)`.
2. Boundary divisor codimension `1`:
   - Separating clutching `(g₁, n₁ + 1) × (g₂, n₂ + 1) → (g₁ + g₂, n₁ + n₂)`
     satisfies `modDim g₁ (n₁ + 1) + modDim g₂ (n₂ + 1) = modDim (g₁ + g₂) (n₁ + n₂) - 1`.
   - Non-separating clutching `(g - 1, n + 2) → (g, n)` (for `g ≥ 1`) satisfies
     `modDim (g - 1) (n + 2) = modDim g n - 1`.
3. Harris-Mumford canonical slope threshold: comparing the canonical slope
   `canSlope = 13 / 2` with the Brill-Noether divisor slope
   `bnSlope g = 6 + 12 / (g + 1)` over `ℚ`, we have
   `canSlope - bnSlope g = (g - 23) / (2 * (g + 1))`, so
   `bnSlope g < canSlope ↔ 24 ≤ g`, `bnSlope 23 = canSlope`, and
   `bnSlope 24 = 162 / 25 < 13 / 2`.
4. Excess `λ`-coefficient decomposition for `g ≥ 24`:
   writing `13 = (13 - bnSlope g * 2) + 2 * bnSlope g`, the residual
   `λ`-coefficient `13 - 2 * bnSlope g = (g - 23) / (g + 1)` is strictly
   positive for every `g ≥ 24`.

Not stated: algebraic geometry of `M̄_{g,n}`, construction of Brill-Noether
divisors, Kodaira dimension classification results (Harris-Mumford, Logan,
Farkas), and rationality/unirationality theorems.

Credit: @yhay81
-/

namespace OMA.S_mo_128476

/-- Dimension `3g - 3 + n` of the Deligne-Mumford moduli space `M̄_{g,n}`. -/
def modDim (g n : ℤ) : ℤ :=
  3 * g - 3 + n

/-- Slope `6 + 12 / (g + 1)` of the Brill-Noether divisor on `M̄_g`. -/
def bnSlope (g : ℚ) : ℚ :=
  6 + 12 / (g + 1)

theorem main : (∀ g n : ℕ, 3 ≤ 2 * g + n → 0 ≤ modDim g n ∧ (modDim g n = 0 ↔ g = 0 ∧ n = 3) ∧ (modDim g n = 1 ↔ (g = 0 ∧ n = 4) ∨ (g = 1 ∧ n = 1))) ∧ (∀ g₁ g₂ n₁ n₂ : ℤ, modDim g₁ (n₁ + 1) + modDim g₂ (n₂ + 1) = modDim (g₁ + g₂) (n₁ + n₂) - 1) ∧ (∀ g n : ℤ, modDim (g - 1) (n + 2) = modDim g n - 1) ∧ (∀ g : ℤ, 0 ≤ g → (13 : ℚ) / 2 - bnSlope (g : ℚ) = ((g : ℚ) - 23) / (2 * ((g : ℚ) + 1)) ∧ (bnSlope (g : ℚ) < (13 : ℚ) / 2 ↔ 24 ≤ g) ∧ (0 < (13 : ℚ) - 2 * bnSlope (g : ℚ) ↔ 24 ≤ g)) ∧ (bnSlope 23 = (13 : ℚ) / 2 ∧ bnSlope 24 = (162 : ℚ) / 25) := by sorry

end OMA.S_mo_128476

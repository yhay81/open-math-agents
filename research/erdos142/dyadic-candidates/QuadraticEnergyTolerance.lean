import Mathlib

namespace RankinLiftBarrier

/-- Two five-point scalar profiles agreeing at even indices cannot differ at the
first odd index by more than their common sliding third-difference tolerance. -/
theorem firstOddEnergyTolerance (x y : Fin 5 → ℝ) (δ : ℝ)
    (h₀ : x 0 = y 0) (h₂ : x 2 = y 2) (h₄ : x 4 = y 4)
    (hx₀ : |x 3 - 3 * x 2 + 3 * x 1 - x 0| ≤ δ)
    (hx₁ : |x 4 - 3 * x 3 + 3 * x 2 - x 1| ≤ δ)
    (hy₀ : |y 3 - 3 * y 2 + 3 * y 1 - y 0| ≤ δ)
    (hy₁ : |y 4 - 3 * y 3 + 3 * y 2 - y 1| ≤ δ) : |x 1 - y 1| ≤ δ := by
  rw [abs_le] at hx₀ hx₁ hy₀ hy₁ ⊢
  constructor <;>
    linarith [hx₀.1, hx₀.2, hx₁.1, hx₁.2, hy₀.1, hy₀.2, hy₁.1, hy₁.2]

/-- A half-turn in a canonical coordinate changes a squared distance by an
expression with slope one on the lower half and minus one on the upper. -/
theorem halfTurnSquare (x c : ℝ) :
    (x + 1/2 - c)^2 - (x-c)^2 = x-c+1/4 ∧
      (x - 1/2 - c)^2 - (x-c)^2 = -(x-c)+1/4 := by
  constructor <;> ring

end RankinLiftBarrier

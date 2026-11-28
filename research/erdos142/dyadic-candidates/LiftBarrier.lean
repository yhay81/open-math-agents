import Mathlib

namespace RankinLiftBarrier

/-- The two sliding third-difference equations on a five-term real sequence. -/
def quadraticFive (x : Fin 5 → ℝ) : Prop :=
  x 3 - 3 * x 2 + 3 * x 1 - x 0 = 0 ∧
    x 4 - 3 * x 3 + 3 * x 2 - x 1 = 0

/-- The three even entries determine the entire quadratic five-term sequence. -/
theorem determinedByEven (x y : Fin 5 → ℝ) (hx : quadraticFive x)
    (hy : quadraticFive y) (h₀ : x 0 = y 0) (h₂ : x 2 = y 2)
    (h₄ : x 4 = y 4) : x = y := by
  obtain ⟨hx₀, hx₁⟩ := hx
  obtain ⟨hy₀, hy₁⟩ := hy
  funext i
  fin_cases i <;> dsimp <;> linarith

/-- Third finite difference without division, valid also in a torus. -/
def thirdDifference {G : Type*} [AddCommGroup G] (x₀ x₁ x₂ x₃ : G) : G :=
  x₃ - 3 • x₂ + 3 • x₁ - x₀

theorem thirdDifference_add {G : Type*} [AddCommGroup G]
    (a b c d w x y z : G) :
    thirdDifference (a+w) (b+x) (c+y) (d+z) =
      thirdDifference a b c d + thirdDifference w x y z := by
  unfold thirdDifference
  simp only [nsmul_add]
  abel

theorem alternatingThird {G : Type*} [AddCommGroup G] (t : G) :
    thirdDifference 0 t 0 t = 4 • t ∧
      thirdDifference t 0 t 0 = -(4 • t) := by
  constructor <;> unfold thirdDifference <;> abel

/-- Twisting the odd entries by a four-torsion point preserves both equations. -/
theorem twistQuadraticFive {G : Type*} [AddCommGroup G] (t : G) (ht : 4 • t = 0)
    (a b c d e : G) (h₀ : thirdDifference a b c d = 0)
    (h₁ : thirdDifference b c d e = 0) :
    thirdDifference a (b+t) c (d+t) = 0 ∧
      thirdDifference (b+t) c (d+t) e = 0 := by
  have hfirst := thirdDifference_add a b c d 0 t 0 t
  have hlast := thirdDifference_add b c d e t 0 t 0
  simpa [h₀, h₁, (alternatingThird t).1, (alternatingThird t).2, ht] using
    And.intro hfirst hlast

/-- For degree one the alternating correction has second differences ±2t. -/
theorem alternatingSecond {G : Type*} [AddCommGroup G] (t : G) :
    (0 : G) - 2 • t + 0 = -(2 • t) ∧ t - 2 • (0 : G) + t = 2 • t := by
  constructor <;> abel

end RankinLiftBarrier

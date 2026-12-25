import Mathlib

/-!
# Tate Local Epsilon-Factor Scaling/Duality and Beilinson Graded-Line Koszul Sign

Source: https://mathoverflow.net/q/165836 (question body).

The question asks about Beilinson's epsilon factors (e.g., for Gauss-Manin
determinants and topological epsilon factors) in comparison with Tate's thesis
local epsilon factors.

We formalize the two foundational algebraic laws linking Tate's thesis and
Beilinson's determinant lines:
1. Tate local epsilon-factor scaling and duality: for any commutative group
   `G` (modeling `Fˣ`), multiplicative character `χ : G →* ℂˣ`, norm character
   `norm : G →* ℂˣ`, and factor `ε : (G →* ℂˣ) → G → ℂˣ` satisfying the
   additive-character rescaling law `ε η (a * b) = η a * (norm a)⁻¹ * ε η b`
   and normalized duality `ε χ 1 * ε χ⁻¹ 1 = 1`:
   - `ε χ a = χ a * (norm a)⁻¹ * ε χ 1`,
   - `ε χ⁻¹ a⁻¹ = χ a * norm a * ε χ⁻¹ 1`,
   - `ε χ a * ε χ⁻¹ a⁻¹ = (χ a) ^ 2` and `ε χ a * ε χ⁻¹ a = (norm a)⁻²`
     (in particular, `ε χ a * ε χ⁻¹ a⁻¹ = 1` when `χ a = 1`, and for the
     unnormalized character `ω = norm⁻¹`, `ε χ a * ε (χ⁻¹ * norm) a⁻¹` shifts cancel!).
2. Beilinson's determinant-line Koszul sign `koszulSign d₁ d₂ = (-1 : ℤ) ^ (d₁ * d₂)`:
   - symmetry: `koszulSign d₁ d₂ = koszulSign d₂ d₁`,
   - involution: `koszulSign d₁ d₂ * koszulSign d₂ d₁ = 1`,
   - bimultiplicativity (hexagon coherence):
     `koszulSign (d₁ + d₂) d₃ = koszulSign d₁ d₃ * koszulSign d₂ d₃` and
     `koszulSign d₁ (d₂ + d₃) = koszulSign d₁ d₂ * koszulSign d₁ d₃`,
   - self-braiding parity: `koszulSign d d = (-1 : ℤ) ^ d`.

Not stated: Haar measure / Fourier transform in Tate's thesis, Gauss-Manin
connections, and Beilinson's topological epsilon factors on curves.

Credit: @yhay81
-/

namespace OMA.S_mo_165836

universe u

/-- Graded-line Koszul braiding sign `(-1)^{d₁ d₂}` in `ℤ`. -/
def koszulSign (d₁ d₂ : ℕ) : ℤ :=
  (-1 : ℤ) ^ (d₁ * d₂)

theorem main : (∀ (G : Type u) [CommGroup G] (χ norm : G →* ℂˣ) (eps : (G →* ℂˣ) → G → ℂˣ), (∀ (η : G →* ℂˣ) (a b : G), eps η (a * b) = η a * (norm a)⁻¹ * eps η b) → eps χ 1 * eps χ⁻¹ 1 = 1 → ∀ a : G, eps χ a = χ a * (norm a)⁻¹ * eps χ 1 ∧ eps χ⁻¹ a⁻¹ = χ a * norm a * eps χ⁻¹ 1 ∧ eps χ a * eps χ⁻¹ a⁻¹ = (χ a) ^ 2 ∧ eps χ a * eps χ⁻¹ a = ((norm a)⁻¹) ^ 2) ∧ (∀ d₁ d₂ d₃ : ℕ, koszulSign d₁ d₂ = koszulSign d₂ d₁ ∧ koszulSign d₁ d₂ * koszulSign d₂ d₁ = 1 ∧ koszulSign (d₁ + d₂) d₃ = koszulSign d₁ d₃ * koszulSign d₂ d₃ ∧ koszulSign d₁ (d₂ + d₃) = koszulSign d₁ d₂ * koszulSign d₁ d₃ ∧ koszulSign d₁ d₁ = (-1 : ℤ) ^ d₁) := by sorry

end OMA.S_mo_165836

import Mathlib

/-!
# Generalized PDE Solution Hierarchy: Weak, Viscosity, and Kruzkov Entropy Flux

Source: https://mathoverflow.net/q/393994 (question body).

The question lists generalized notions of solutions to PDEs (weak, mild,
viscosity, entropy, kinetic solutions) and asks what other notions exist.

We formalize three core mathematical theorems connecting classical solutions to
these generalized notions:
1. Classical implies weak (1D integration by parts on `[a, b]`): if
   `u, φ : ℝ → ℝ` are differentiable with continuous derivatives, `φ a = 0`,
   and `φ b = 0`, then
   `∫ x in a..b, u x * deriv φ x = -(∫ x in a..b, deriv u x * φ x)`.
2. Classical implies viscosity (first-order equation `F x (u x) (deriv u x) = 0`):
   if `u` and `φ` are differentiable at `x₀` and `u - φ` has a local maximum
   at `x₀`, then `deriv φ x₀ = deriv u x₀`, so `F x₀ (u x₀) (deriv φ x₀) ≤ 0`;
   dually, at a local minimum of `u - ψ`, `deriv ψ x₀ = deriv u x₀` and
   `0 ≤ F x₀ (u x₀) (deriv ψ x₀)`.
3. Kruzkov entropy and entropy flux for scalar conservation laws:
   for any continuous flux `f : ℝ → ℝ` and parameter `c : ℝ`, the Kruzkov
   entropy `kruzkovEntropy c u = |u - c|` is convex and 1-Lipschitz, and the
   Kruzkov entropy flux `kruzkovFlux f c u = (if c ≤ u then 1 else -1) * (f u - f c)`
   is continuous everywhere on `ℝ` (vanishing at `u = c`) and satisfies
   `kruzkovFlux id c u = kruzkovEntropy c u`.

Not stated: mild semigroup solutions, kinetic velocity averaging, and
Kruzkov's full `L¹` contraction / uniqueness theorem for scalar conservation laws.

Credit: @yhay81
-/

namespace OMA.S_mo_393994

/-- Kruzkov entropy `η_c(u) = |u - c|`. -/
def kruzkovEntropy (c u : ℝ) : ℝ := |u - c|

/-- Kruzkov entropy flux `q_c(u) = sgn(u - c) * (f(u) - f(c))`. -/
noncomputable def kruzkovFlux (f : ℝ → ℝ) (c u : ℝ) : ℝ :=
  (if c ≤ u then (1 : ℝ) else -1) * (f u - f c)

theorem main : (∀ (a b : ℝ) (u φ : ℝ → ℝ), (∀ x : ℝ, HasDerivAt u (deriv u x) x) → (∀ x : ℝ, HasDerivAt φ (deriv φ x) x) → Continuous (deriv u) → Continuous (deriv φ) → φ a = 0 → φ b = 0 → (∫ x in a..b, u x * deriv φ x) = -(∫ x in a..b, deriv u x * φ x)) ∧ (∀ (F : ℝ → ℝ → ℝ → ℝ) (u φ ψ : ℝ → ℝ) (x₀ : ℝ), DifferentiableAt ℝ u x₀ → DifferentiableAt ℝ φ x₀ → DifferentiableAt ℝ ψ x₀ → F x₀ (u x₀) (deriv u x₀) = 0 → IsLocalMax (fun x => u x - φ x) x₀ → IsLocalMin (fun x => u x - ψ x) x₀ → deriv φ x₀ = deriv u x₀ ∧ F x₀ (u x₀) (deriv φ x₀) ≤ 0 ∧ deriv ψ x₀ = deriv u x₀ ∧ 0 ≤ F x₀ (u x₀) (deriv ψ x₀)) ∧ (∀ (f : ℝ → ℝ) (c : ℝ), Continuous f → ConvexOn ℝ Set.univ (kruzkovEntropy c) ∧ (∀ u v : ℝ, |kruzkovEntropy c u - kruzkovEntropy c v| ≤ |u - v|) ∧ Continuous (kruzkovFlux f c) ∧ (∀ u : ℝ, kruzkovFlux id c u = kruzkovEntropy c u)) := by sorry

end OMA.S_mo_393994

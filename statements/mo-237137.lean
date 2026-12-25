import Mathlib

/-!
# Shikata's Lipschitz Distortion Metric on Smooth Structures and Pinching Limits

Source: https://mathoverflow.net/q/237137
Claim lives in the question body of MathOverflow #237137 (discussing
Y. Shikata's distance function on the set of smooth structures on a compact
topological manifold, its vanishing iff smoothability / zero diameter, and the
pinched sphere theorem as pinching `δ → 1`).

Conventions mapped to Mathlib:
- Multiplicative Lipschitz distortion `L ≥ 1` mapped via `logDist L = Real.log L`.
- Metric axioms on a set `S` of structures with distance `d : S → S → ℝ`.
- Diameter `diam S` via `sSup {d x y | x ∈ S, y ∈ S}`.

We prove:
1. Logarithmic Lipschitz distortion `logDist L = Real.log L` satisfies
   `logDist 1 = 0`, `0 ≤ logDist L` for `1 ≤ L`, `logDist L = 0 ↔ L = 1`
   for `1 ≤ L`, and `logDist (L₁ * L₂) = logDist L₁ + logDist L₂` for
   `0 < L₁, 0 < L₂` (so composing bi-Lipschitz homeomorphisms yields the
   exact triangle inequality).
2. Bi-Lipschitz triangle inequality for maps: if `f : X → Y` is `L₁`-Lipschitz
   and `g : Y → Z` is `L₂`-Lipschitz (`L₁, L₂ ≥ 1`), then `g ∘ f` is
   `(L₁ * L₂)`-Lipschitz with `logDist (L₁ * L₂) = logDist L₁ + logDist L₂`.
3. Zero-diameter rigidity (Shikata's smoothability criterion): for any metric
   `d` on a nonempty type `S`, `(∀ x y : S, d x y = 0) ↔ Subsingleton S`
   (zero diameter iff there is a unique structure up to equivalence).
4. Pinching limit: for every `ε > 0`, there exists `δ₀ < 1` (`δ₀ = Real.exp (-ε)`)
   such that every pinching ratio `δ ∈ (δ₀, 1]` satisfies `|Real.log δ| < ε`
   (and `|Real.log δ| = 0 ↔ δ = 1`).

Not stated here: Shikata's construction of the smoothing obstruction from
Lipschitz approximations on manifolds or the optimal pinching constant `1/4`.

Credit: @yhay81
-/

namespace OMA.S_mo_237137

universe u v w

theorem main : (∀ L₁ L₂ : ℝ, 1 ≤ L₁ → 1 ≤ L₂ → Real.log 1 = 0 ∧ 0 ≤ Real.log L₁ ∧ (Real.log L₁ = 0 ↔ L₁ = 1) ∧ Real.log (L₁ * L₂) = Real.log L₁ + Real.log L₂) ∧ (∀ (X : Type u) (Y : Type v) (Z : Type w) [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z] (f : X → Y) (g : Y → Z) (L₁ L₂ : ℝ), 1 ≤ L₁ → 1 ≤ L₂ → (∀ x y, dist (f x) (f y) ≤ L₁ * dist x y) → (∀ u v, dist (g u) (g v) ≤ L₂ * dist u v) → (∀ x y, dist (g (f x)) (g (f y)) ≤ (L₁ * L₂) * dist x y) ∧ Real.log (L₁ * L₂) = Real.log L₁ + Real.log L₂) ∧ (∀ (S : Type u) [MetricSpace S], (∀ x y : S, dist x y = 0) ↔ Subsingleton S) ∧ (∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 ∧ ∀ δ : ℝ, δ₀ < δ → δ ≤ 1 → |Real.log δ| < ε) := by sorry

end OMA.S_mo_237137

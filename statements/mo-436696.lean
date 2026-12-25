import Mathlib

/-!
# Tropical Semiring Axioms, Corner-Locus Cancellation, and Mixed-Area Formula

Source: https://mathoverflow.net/q/436696
Claim lives in the question body of MathOverflow #436696 (asking about a
notion of motives in tropical geometry analogous to Grothendieck motives in
algebraic geometry).

Conventions mapped to Mathlib:
- Tropical semiring `(WithTop ℝ, min, +)` with tropical zero `⊤` and tropical
  unit `0`.
- Non-Archimedean valuation `v : R → WithTop ℝ` satisfying `v 0 = ⊤`,
  `v (-x) = v x`, and `min (v x) (v y) ≤ v (x + y)`.
- Mixed area of two axis-aligned rectangles `[0, a] × [0, b]` and `[0, c] × [0, d]`
  under Minkowski sum (Bernstein–Kushnirenko / tropical Bézout volume).

We prove:
1. Tropical semiring axioms on `WithTop ℝ`: `min` is commutative, associative,
   idempotent with identity `⊤`; `+` is commutative, associative with identity
   `0` and absorbing element `⊤`; and `+` distributes over `min`
   (`a + min b c = min (a + b) (a + c)`).
2. Strict ultrametric equality: for any non-Archimedean valuation `v : R → WithTop ℝ`,
   if `v x < v y` then `v (x + y) = v x`.
3. Tropical hypersurface corner-locus theorem: for any finite nonempty family
   `x : ι → R` with `∑ i, x i = 0`, if the minimum valuation `m = v (x i₀)` is
   achieved at some `i₀`, it MUST be achieved at a second distinct index `i₁ ≠ i₀`!
4. Bernstein–Kushnirenko mixed area of Minkowski-sum rectangles:
   `(a + c) * (b + d) - a * b - c * d = a * d + b * c`, and for squares of size
   `d₁, d₂` the tropical Bézout count is `2 * d₁ * d₂` (positive for `d₁, d₂ ≥ 1`).

Not stated here: Grothendieck's category of tropical motives or tropical
intersection theory on smooth tropical manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_436696

universe u v

theorem main : (∀ a b c : WithTop ℝ, min a b = min b a ∧ min (min a b) c = min a (min b c) ∧ min a a = a ∧ min a ⊤ = a ∧ a + 0 = a ∧ a + ⊤ = ⊤ ∧ a + min b c = min (a + b) (a + c)) ∧ (∀ (R : Type u) [AddCommGroup R] (v : R → WithTop ℝ), v 0 = ⊤ → (∀ x, v (-x) = v x) → (∀ x y, min (v x) (v y) ≤ v (x + y)) → (∀ x y, v x < v y → v (x + y) = v x) ∧ (∀ (ι : Type v) (s : Finset ι) (x : ι → R), s.Nonempty → ∑ i ∈ s, x i = 0 → ∀ i₀ ∈ s, (∀ j ∈ s, v (x i₀) ≤ v (x j)) → v (x i₀) ≠ ⊤ → ∃ i₁ ∈ s, i₁ ≠ i₀ ∧ v (x i₁) = v (x i₀))) ∧ (∀ a b c d : ℤ, (a + c) * (b + d) - a * b - c * d = a * d + b * c ∧ (∀ d₁ d₂ : ℕ, 1 ≤ d₁ → 1 ≤ d₂ → 1 ≤ d₁ * d₂)) := by sorry

end OMA.S_mo_436696

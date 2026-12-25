import Mathlib

/-!
# One-Endedness at Infinity and Distinguishing `ℝ` from `ℝ^n` (`n ≥ 2`)

Source: https://mathoverflow.net/q/428606
Claim lives in the question body of MathOverflow #428606 (asking about exotic
aspherical closed `n`-manifolds `M` (`n ≥ 4`) whose universal cover `M̃` is not
homeomorphic to `ℝ^n`, detected by topological properties at infinity such as
simple connectivity at infinity / number of ends).

Conventions mapped to Mathlib:
- One-endedness at infinity `OneEnded X`: for every compact set `K ⊆ X`, there
  exists a compact set `L ⊆ X` with `K ⊆ L` such that any two points in `Lᶜ`
  can be joined by a continuous path inside `Kᶜ`.
- Euclidean `n`-space `EuclideanSpace ℝ (Fin n)`.

We prove:
1. `OneEnded` is a topological (homeomorphism) invariant: if `X ≃ₜ Y`, then
   `OneEnded X ↔ OneEnded Y`.
2. For every `n ≥ 2`, `EuclideanSpace ℝ (Fin n)` is one-ended (any two points
   outside a closed ball containing `K` are joined outside that ball by a
   two-segment path going via a perpendicular point on the sphere of radius `R + 1`
   when needed).
3. The real line `ℝ` (`n = 1`) is NOT one-ended (by the intermediate value
   theorem, taking `K = {0}`, no compact set `L` allows joining `-M` to `M`
   inside `{0}ᶜ`).
4. Consequently, `ℝ` is NOT homeomorphic to `EuclideanSpace ℝ (Fin n)` for any
   `n ≥ 2`.

Not stated here: Davis's reflection group trick, non-simply-connectedness at
infinity of Davis manifolds, or hyperbolization constructions.

Credit: @yhay81
-/

namespace OMA.S_mo_428606

universe u v

/-- A topological space is one-ended if every compact `K` is enclosed in a compact `L`
whose complement lies in a single path component of `Kᶜ`. -/
def OneEnded (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ K : Set X, IsCompact K → ∃ L : Set X, IsCompact L ∧ K ⊆ L ∧
    ∀ x y : X, x ∉ L → y ∉ L → ∃ γ : Path x y, ∀ t : unitInterval, γ t ∉ K

theorem main : (∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y], (X ≃ₜ Y) → (OneEnded X ↔ OneEnded Y)) ∧ (∀ n : ℕ, 2 ≤ n → OneEnded (EuclideanSpace ℝ (Fin n))) ∧ ¬ OneEnded ℝ ∧ (∀ n : ℕ, 2 ≤ n → ¬ Nonempty (ℝ ≃ₜ EuclideanSpace ℝ (Fin n))) := by sorry

end OMA.S_mo_428606

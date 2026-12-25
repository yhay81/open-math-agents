import Mathlib

/-!
# Complete Metrics on Exotic ℝ⁴s: Scalar Curvature Rescaling, Splitting, and Completeness

Source: https://mathoverflow.net/q/89415 (question body and comments C1–C2).

The question asks about complete Riemannian metrics on exotic `ℝ⁴`s (contrasting
non-complete Kähler–Einstein metrics on open subsets of `ℂℙ²` with complete metrics
of constant negative scalar curvature `-1` of Aubin / Bland–Kalka / Lohkamp, and
Cheeger–Gromoll splitting).

We formalize four exact metric-geometric theorems underlying this comparison:
1. **Unique scalar-curvature normalization to `-1` (comment C2):**
   under a constant conformal rescaling `g ↦ λ² g` (`λ > 0`), scalar curvature scales
   by `R ↦ R / λ²`. For **every** strictly negative curvature `R < 0`, there exists a
   **unique** positive scaling factor `λ > 0` (namely `λ = √(-R)`) such that
   **`R / λ² = -1`** (and no positive scaling ever flips the sign of `R`!).
2. **Product metric for Cheeger–Gromoll splitting (`X × ℝ`):**
   for any `MetricSpace X`, define `prodDist p q = √(dist p.1 q.1 ^ 2 + (p.2 - q.2) ^ 2)`:
   - exact non-negativity, symmetry, identity of indiscernibles (`prodDist p q = 0 ↔ p = q`),
   - exact **triangle inequality** (`prodDist p r ≤ prodDist p q + prodDist q r`).
3. **Bi-Lipschitz invariance of Cauchy sequences (completeness stability):**
   if `f : X → Y` satisfies `dist (f x) (f y) ≤ C * dist x y` (`C > 0`), then `f` maps
   every Cauchy sequence in `X` to a Cauchy sequence in `Y` (so bi-Lipschitz equivalent
   metrics preserve completeness!).
4. **Non-completeness of the open half-line `(0, ∞)` (open-subset prototype):**
   the sequence `x_n = 1 / (n + 1)` in `{t : ℝ // 0 < t}` is strictly positive and
   **Cauchy**, yet has **NO** limit in `{t : ℝ // 0 < t}`!

Not formalized: exotic smooth structures on `ℝ⁴`, Greene's bounded-geometry theorem,
or Lohkamp's negative scalar curvature theorem.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_89415

/-- Euclidean product distance `√(d(x₁, x₂)² + (t₁ - t₂)²)` on `X × ℝ`. -/
noncomputable def prodDist {X : Type u} [MetricSpace X] (p q : X × ℝ) : ℝ :=
  Real.sqrt (dist p.1 q.1 ^ 2 + (p.2 - q.2) ^ 2)

theorem main : ∀ (R C : ℝ) (X Y : Type u) [MetricSpace X] [MetricSpace Y] (p q r : X × ℝ) (f : X → Y) (u : ℕ → X), (R < 0 → (∃! lam : ℝ, 0 < lam ∧ R / lam ^ 2 = -1)) ∧ (0 ≤ prodDist p q ∧ prodDist p q = prodDist q p ∧ (prodDist p q = 0 ↔ p = q) ∧ prodDist p r ≤ prodDist p q + prodDist q r) ∧ (0 < C → (∀ x y : X, dist (f x) (f y) ≤ C * dist x y) → CauchySeq u → CauchySeq (f ∘ u)) ∧ (CauchySeq (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ∧ ¬ ∃ t : ℝ, 0 < t ∧ Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds t)) := by sorry

end OMA.S_mo_89415

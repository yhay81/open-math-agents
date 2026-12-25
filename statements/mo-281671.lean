import Mathlib

/-!
# Positive Scalar Curvature on 2D Foliations of 4-Manifolds and Gromov–Lawson Surgery

Source: https://mathoverflow.net/q/281671 (question body and comments C1–C2).

The question considers an oriented closed smooth `4`-manifold `X` admitting a
`2`-dimensional foliation `ℱ` of positive scalar (Gaussian) curvature, asking whether
surgery reducing `b₁(X)` preserves positive leafwise scalar curvature.

We formalize the exact geometric/topological constraints governing leafwise PSC and
surgery on `4`-manifolds:
1. **Gauss–Bonnet topological obstruction for compact PSC leaves:**
   for any compact surface `L` whose total Gaussian curvature equals `2 π χ(L)`
   (Gauss–Bonnet!), if `0 < ∫_L K` (in particular, if `L` has positive scalar curvature
   `K > 0` everywhere on a nonempty compact leaf of positive area `A > 0` with `K ≥ k₀ > 0`!):
   - `0 < 2 * π * χ(L) → 0 < χ(L)` (`χ(L) ≥ 1`),
   - **closed orientable classification:** `χ = 2 - 2 g` with `χ > 0` forces **`g = 0`**
     and **`χ = 2`** (so every compact orientable PSC leaf is topologically **`S²`**!),
   - **closed non-orientable classification:** `χ = 2 - k` (`k ≥ 1`) with `χ > 0` forces
     **`k = 1`** and **`χ = 1`** (so every compact non-orientable PSC leaf is **`ℝℙ²`**!),
   - **exact curvature lower bound:** if `k₀ * area ≤ totK = 2 * π * χ` with `k₀ > 0` and
     `area > 0`, then `area ≤ 2 * π * χ / k₀` (Bonnet–Myers-type area cap!).
2. **Gromov–Lawson surgery codimension criterion (`n - k ≥ 3`) for `4`-manifolds:**
   - killing `b₁` of a closed `4`-manifold performs `1`-surgery (`k = 1`), whose
     codimension is `4 - 1 = 3 ≥ 3` — satisfying the Gromov–Lawson PSC preservation
     threshold! (Whereas `2`-surgery on a `4`-manifold has codimension `2 < 3`!)
   - **Exact ambient vs leafwise dimension:** for a `2`-dimensional leaf `L` (`dim L = 2`),
     **NO** surgery of index `k ≥ 0` on `L` has codimension `2 - k ≥ 3` (since `2 - k ≤ 2 < 3`),
     highlighting the sharp gap between ambient `4`-manifold PSC surgery (`1`-surgery ok!)
     and leafwise `2`-manifold PSC (`S²`/`ℝℙ²` only!).
3. **Additivity of scalar curvature on Riemannian products:**
   `R(M₁ × M₂) = R₁ + R₂`: `0 < R₁ → 0 < R₂ → 0 < R₁ + R₂` (and `S² × S²` has `R = 2 + 2 = 4 > 0`
   with `χ = 2 * 2 = 4`).

Not formalized: Gromov–Lawson's warped-product metric deformation theorem, Reeb
stability, or leafwise PSC persistence under surgery on `4`-manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_281671

/-- Gromov–Lawson codimension condition `k + 3 ≤ n` for `k`-surgery on an `n`-manifold. -/
def isGLSurgery (n k : ℕ) : Prop := k + 3 ≤ n

theorem main : ∀ (chi g k : ℕ) (chiZ : ℤ) (totK k0 area R1 R2 : ℝ), (totK = 2 * Real.pi * (chiZ : ℝ) → 0 < totK → 1 ≤ chiZ) ∧ (0 < (2 - 2 * (g : ℤ)) → g = 0 ∧ (2 - 2 * (g : ℤ)) = 2) ∧ (1 ≤ k → 0 < (2 - (k : ℤ)) → k = 1 ∧ (2 - (k : ℤ)) = 1) ∧ (0 < k0 → 0 < area → k0 * area ≤ 2 * Real.pi * (chi : ℝ) → area ≤ 2 * Real.pi * (chi : ℝ) / k0) ∧ (isGLSurgery 4 0 ∧ isGLSurgery 4 1 ∧ ¬ isGLSurgery 4 2 ∧ ¬ isGLSurgery 4 3) ∧ (∀ j : ℕ, ¬ isGLSurgery 2 j) ∧ (0 < R1 → 0 < R2 → 0 < R1 + R2) := by sorry

end OMA.S_mo_281671

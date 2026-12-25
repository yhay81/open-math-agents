import Mathlib

/-!
# Space of Conformal Classes on the n-Sphere: Möbius Rigidity, Weyl Dimension, and Local Bumps

Source: https://mathoverflow.net/q/384675 (question body and comment C1).

The question notes that the space of conformal classes on `S²` is a single point, and asks
what is known about the space of conformal classes on `Sⁿ` (with comment C1 explaining that
for `n ≥ 3` it is infinite-dimensional because purely local compactly supported conformal
deformations construct arbitrary local conformal invariants at a point).

We formalize the exact mathematical cores behind both halves:
1. **Conformal equivalence & angle preservation:** positive-scalar equivalence
   `g₁ ~ g₂ ↔ ∃ c > 0, g₂ = c • g₁` on symmetric bilinear forms `ℝⁿ × ℝⁿ → ℝ` is an
   equivalence relation preserving orthogonality (`g(u, v) = 0`) and exact cosine angles
   `g(u, v) / √(g(u, u) * g(v, v))`!
2. **2D Möbius conformal maps on `ℂ`:** every `[[a, b], [c, d]] ∈ SL₂(ℂ)` acts via
   `f(z) = (a z + b) / (c z + d)` with exact derivative `f'(z) = 1 / (c z + d)²`
   (Mathlib `HasDerivAt`) whenever `c z + d ≠ 0`, yielding strictly positive conformal
   scaling factor `‖f'(z)‖² = ‖c z + d‖⁻⁴ > 0`!
3. **Exact algebraic Weyl conformal curvature component count:** for `n ≥ 2`, the algebraic
   Riemann curvature space has dimension `riemDim n = n² (n² - 1) / 12` and the symmetric
   Ricci tensor has dimension `ricDim n = n (n + 1) / 2`; their difference
   `weylDim n = n (n + 1) (n + 2) (n - 3) / 12` vanishes identically for `n = 2, 3`
   (`weylDim 3 = 0` — Cotton tensor governs 3D conformal flatness!) and equals **`10`**
   for `n = 4`, **`35`** for `n = 5`, **`84`** for `n = 6`, proving `weylDim n > 0` for
   **all** `n ≥ 4` (with `riemDim n = ricDim n + weylDim n` for all `n ≥ 3`!).
4. **Infinite-dimensionality of compactly supported local deformations (comment C1):**
   for **every** `k : ℕ`, there exist `k` continuous compactly supported functions
   `φ₀, ..., φ_{k-1} : ℝ → ℝ` (explicit tent bumps supported on `(j, j + 1)`) that are
   **linearly independent over `ℝ`** (`LinearIndependent ℝ φ`) and supported inside `[0, k]`,
   demonstrating arbitrary-dimension local families of conformal factors!

Not formalized: the uniformization theorem on `S²`, the Weyl–Schouten theorem, or
Fefferman–Graham ambient-metric conformal invariants.

Credit: @yhay81
-/

namespace OMA.S_mo_384675

/-- Positive-scalar conformal equivalence of two bilinear forms on `Fin n → ℝ`. -/
def ConfEq {n : ℕ} (g₁ g₂ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ u v, g₂ u v = c * g₁ u v

/-- Algebraic curvature component count `n² (n² - 1) / 12`. -/
def riemDim (n : ℕ) : ℕ := n ^ 2 * (n ^ 2 - 1) / 12

/-- Symmetric Ricci tensor component count `n (n + 1) / 2`. -/
def ricDim (n : ℕ) : ℕ := n * (n + 1) / 2

/-- Independent Weyl conformal curvature tensor components `n(n+1)(n+2)(n-3)/12`. -/
def weylDim (n : ℕ) : ℕ := n * (n + 1) * (n + 2) * (n - 3) / 12

/-- Continuous tent bump supported on `(j, j + 1)` peaking at `j + 1/2`. -/
noncomputable def tentBump (j : ℕ) (x : ℝ) : ℝ :=
  max 0 (1 - 2 * |x - ((j : ℝ) + 1 / 2)|)

theorem main : ∀ (n k : ℕ) (g₁ g₂ g₃ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (u v : Fin n → ℝ) (a b c d z : ℂ), (ConfEq g₁ g₁ ∧ (ConfEq g₁ g₂ → ConfEq g₂ g₁) ∧ (ConfEq g₁ g₂ → ConfEq g₂ g₃ → ConfEq g₁ g₃)) ∧ (ConfEq g₁ g₂ → (g₁ u v = 0 ↔ g₂ u v = 0) ∧ (0 < g₁ u u → 0 < g₁ v v → g₂ u v / Real.sqrt (g₂ u u * g₂ v v) = g₁ u v / Real.sqrt (g₁ u u * g₁ v v))) ∧ (a * d - b * c = 1 → c * z + d ≠ 0 → HasDerivAt (fun w : ℂ => (a * w + b) / (c * w + d)) (1 / (c * z + d) ^ 2) z ∧ 0 < ‖1 / (c * z + d) ^ 2‖ ^ 2) ∧ (weylDim 3 = 0 ∧ weylDim 4 = 10 ∧ weylDim 5 = 35 ∧ weylDim 6 = 84) ∧ (4 ≤ n → 0 < weylDim n) ∧ (3 ≤ n → riemDim n = ricDim n + weylDim n) ∧ (∀ j : ℕ, Continuous (tentBump j) ∧ (∀ x : ℝ, x ∉ Set.Ioo (j : ℝ) ((j : ℝ) + 1) → tentBump j x = 0) ∧ tentBump j ((j : ℝ) + 1 / 2) = 1) ∧ LinearIndependent ℝ (fun j : Fin k => tentBump j.val) := by sorry

end OMA.S_mo_384675

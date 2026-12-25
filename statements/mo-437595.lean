import Mathlib

/-!
# The 11/8-Conjecture, Furuta's 10/8-Inequality, and Spin 4-Manifold Geography

Source: https://mathoverflow.net/q/437595 (question body and comments C1–C2).

The question reviews the `11/8`-conjecture for closed oriented smooth spin `4`-manifolds
(`b₂(M) ≥ (11/8) |σ(M)|`) and Furuta's `10/8`-inequality (`b₂(M) ≥ (10/8) |σ(M)| + 2` for
`σ ≠ 0`), asking whether Furuta's theorem can be derived from Heegaard Floer theory.

We formalize the exact lattice-theoretic, Rohlin-divisibility, and geography arithmetic:
1. **Even unimodular signature invariants `(b₂⁺, b₂⁻)` (`b₂ = b₂⁺ + b₂⁻`, `σ = b₂⁺ - b₂⁻`):**
   - `|σ| ≤ b₂` and `b₂ ≡ σ (mod 2)` (`2 * b₂⁺ = b₂ + σ`, `2 * b₂⁻ = b₂ - σ`),
   - **exact connected-sum additivity:** `b₂` and `σ` are additive under `#` (`(b₂⁺₁ + b₂⁺₂, b₂⁻₁ + b₂⁻₂)`),
     and the `11/8`-bound is **closed under connected sums** (`8 * b₂₁ ≥ 11 * |σ₁|` and
     `8 * b₂₂ ≥ 11 * |σ₂|` imply `8 * (b₂₁ + b₂₂) ≥ 11 * |σ₁ + σ₂|`),
   - **exact `K3` sharpness:** for `K3` (`(b₂⁺, b₂⁻) = (3, 19)`), `σ = -16`, `16 ∣ σ`,
     `b₂ = 22`, and **`8 * b₂ = 11 * |σ|` (EXACT equality in `11/8`!)** AND
     **`8 * b₂ = 10 * |σ| + 16` (EXACT equality in Furuta's `b₂ = (10/8) |σ| + 2`!)**,
   - **exact comparison `Furuta(10/8 + 2) ≤ 11/8` for ALL smooth spin manifolds with `σ ≠ 0`:**
     given Rohlin's divisibility `16 ∣ σ` and `σ ≠ 0`, **`|σ| ≥ 16`**, hence
     **`10 * |σ| + 16 ≤ 11 * |σ|`** (equality iff `|σ| = 16`, i.e., `K3` geography!) —
     so the `11/8`-conjecture **strictly implies** Furuta's `10/8`-theorem whenever `|σ| > 16`!
   - **exact `(k K3) # (l S² × S²)` realization:** for all `k, l : ℕ`, the pair
     `(3 * k + l, 19 * k + l)` satisfies `16 ∣ σ`, `8 * b₂ ≥ 11 * |σ|` (with equality iff `l = 0`),
     and `8 * b₂ ≥ 10 * |σ| + 16` whenever `k ≥ 1`!
2. **Exact even-unimodular lattice discriminant check:** the hyperbolic plane `H = [[0, 1], [1, 0]]`
   has `det = -1`, `trace = 0`, and even quadratic form `2 x y` (`∀ x y : ℤ, Even (2 * x * y)`).

Not formalized: Seiberg–Witten equations, Furuta's `Pin(2)`-equivariant `K`-theory proof,
Rohlin's theorem itself, or Heegaard Floer homology.

Credit: @yhay81
-/

namespace OMA.S_mo_437595

/-- Second Betti number `b₂ = b₂⁺ + b₂⁻`. -/
def betti2 (bp bm : ℕ) : ℕ := bp + bm

/-- Signature `σ = b₂⁺ - b₂⁻ : ℤ`. -/
def sig4 (bp bm : ℕ) : ℤ := (bp : ℤ) - (bm : ℤ)

/-- Integral `11/8`-conjecture inequality: `11 * |σ| ≤ 8 * b₂`. -/
def sat11_8 (bp bm : ℕ) : Prop := 11 * |sig4 bp bm| ≤ 8 * (betti2 bp bm : ℤ)

/-- Integral Furuta `10/8 + 2` inequality: `10 * |σ| + 16 ≤ 8 * b₂`. -/
def satFuruta (bp bm : ℕ) : Prop := 10 * |sig4 bp bm| + 16 ≤ 8 * (betti2 bp bm : ℤ)

theorem main : ∀ (bp bm bp₁ bm₁ bp₂ bm₂ k l : ℕ) (x y : ℤ), (|sig4 bp bm| ≤ (betti2 bp bm : ℤ) ∧ 2 * (bp : ℤ) = (betti2 bp bm : ℤ) + sig4 bp bm ∧ 2 * (bm : ℤ) = (betti2 bp bm : ℤ) - sig4 bp bm ∧ ((betti2 bp bm : ℤ) - sig4 bp bm) % 2 = 0) ∧ (betti2 (bp₁ + bp₂) (bm₁ + bm₂) = betti2 bp₁ bm₁ + betti2 bp₂ bm₂ ∧ sig4 (bp₁ + bp₂) (bm₁ + bm₂) = sig4 bp₁ bm₁ + sig4 bp₂ bm₂ ∧ (sat11_8 bp₁ bm₁ → sat11_8 bp₂ bm₂ → sat11_8 (bp₁ + bp₂) (bm₁ + bm₂))) ∧ (sig4 3 19 = -16 ∧ (16 : ℤ) ∣ sig4 3 19 ∧ 8 * (betti2 3 19 : ℤ) = 11 * |sig4 3 19| ∧ 8 * (betti2 3 19 : ℤ) = 10 * |sig4 3 19| + 16) ∧ ((16 : ℤ) ∣ sig4 bp bm → sig4 bp bm ≠ 0 → 16 ≤ |sig4 bp bm| ∧ 10 * |sig4 bp bm| + 16 ≤ 11 * |sig4 bp bm| ∧ (sat11_8 bp bm → satFuruta bp bm) ∧ (16 < |sig4 bp bm| → 10 * |sig4 bp bm| + 16 < 11 * |sig4 bp bm|)) ∧ ((16 : ℤ) ∣ sig4 (3 * k + l) (19 * k + l) ∧ sat11_8 (3 * k + l) (19 * k + l) ∧ (8 * (betti2 (3 * k + l) (19 * k + l) : ℤ) = 11 * |sig4 (3 * k + l) (19 * k + l)| ↔ l = 0) ∧ (1 ≤ k → satFuruta (3 * k + l) (19 * k + l))) ∧ ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det = -1 ∧ Even (2 * x * y)) := by sorry

end OMA.S_mo_437595

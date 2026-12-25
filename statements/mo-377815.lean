import Mathlib

/-!
# Ahlfors–Bers Simultaneous Uniformization: Möbius Group Action and Cross-Ratio Invariance

Source: https://mathoverflow.net/q/377815 (question body and comments C1–C4).

The question discusses the general Ahlfors–Bers theorem identifying the deformation space
`HM_{hom}(N) ≅ 𝔗(G)` of cocompact hyperbolic metrics on the interior of a compact oriented
hyperbolic 3-manifold `M` (with boundary components `S_i` of genus `g_i ≥ 2`) with the
product of Teichmüller spaces modulo `Mod₀(S_i)`.

We formalize the exact `PSL(2, ℂ)` Möbius geometry and Teichmüller dimension formulas:
1. **Möbius transformation action of `GL(2, ℂ)` on `ℂ`:**
   define `mobius A z = (A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1)`.
   - **exact `PSL(2, ℂ)` projective invariance:** for every `c : ℂ` with `c ≠ 0`,
     `mobius (c • A) z = mobius A z` (so the action factors through `PGL(2, ℂ)` / `PSL(2, ℂ)`!),
   - **exact identity law:** `mobius 1 z = z`,
   - **exact cocycle / homomorphism law:** `mobius (A * B) z = mobius A (mobius B z)`
     whenever the denominator `B 1 0 * z + B 1 1 ≠ 0` and `A 1 0 * mobius B z + A 1 1 ≠ 0`,
   - **exact cross-ratio invariance:** for any `A : Matrix (Fin 2) (Fin 2) ℂ` with
     `A.det ≠ 0` and any four points `z₁, z₂, z₃, z₄ : ℂ` where all denominators
     `denom A z_i ≠ 0`, `z₁ ≠ z₄`, `z₂ ≠ z₃`,
     **`crossRatio (mobius A z₁) (mobius A z₂) (mobius A z₃) (mobius A z₄) = crossRatio z₁ z₂ z₃ z₄`**!
2. **Exact Ahlfors–Bers Teichmüller dimension formula:**
   for a finite family of boundary surfaces `S_i` (`i : Fin k`) of genera `g i ≥ 2`:
   - `dim_ℝ ∏ Teich(S_i) = ∑ i, (6 * g i - 6) = 3 * ∑ i, (2 * g i - 2)`,
   - each boundary factor has real dimension `≥ 6` (complex dimension `3 * g i - 3 ≥ 3`),
   - and the boundary Euler characteristic satisfies `∑ i, (2 - 2 * g i : ℤ) = -∑ i, (2 * g i - 2 : ℤ)`
     so `dim_ℝ ∏ Teich(S_i) = -3 * χ(∂M)`!

Not formalized: quasi-conformal mapping theory, measurable Riemann mapping theorem, or
the mapping class group quotient `Mod₀(S_i)` on Bers slices.

Credit: @yhay81
-/

namespace OMA.S_mo_377815

/-- Möbius denominator `c z + d` of a `2 × 2` complex matrix `A`. -/
def mobDenom (A : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) : ℂ :=
  A 1 0 * z + A 1 1

/-- Möbius transformation `z ↦ (a z + b) / (c z + d)` on `ℂ`. -/
noncomputable def mobius (A : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) : ℂ :=
  (A 0 0 * z + A 0 1) / mobDenom A z

/-- Cross-ratio `((z₁ - z₃)(z₂ - z₄)) / ((z₁ - z₄)(z₂ - z₃))` of four complex points. -/
noncomputable def crossRatio (z₁ z₂ z₃ z₄ : ℂ) : ℂ :=
  ((z₁ - z₃) * (z₂ - z₄)) / ((z₁ - z₄) * (z₂ - z₃))

theorem main : ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ) (c z z₁ z₂ z₃ z₄ : ℂ) (k : ℕ) (g : Fin k → ℕ), (c ≠ 0 → mobius (c • A) z = mobius A z) ∧ (mobius 1 z = z) ∧ (mobDenom B z ≠ 0 → mobDenom A (mobius B z) ≠ 0 → mobius (A * B) z = mobius A (mobius B z)) ∧ (A.det ≠ 0 → mobDenom A z₁ ≠ 0 → mobDenom A z₂ ≠ 0 → mobDenom A z₃ ≠ 0 → mobDenom A z₄ ≠ 0 → z₁ ≠ z₄ → z₂ ≠ z₃ → crossRatio (mobius A z₁) (mobius A z₂) (mobius A z₃) (mobius A z₄) = crossRatio z₁ z₂ z₃ z₄) ∧ ((∀ i, 2 ≤ g i) → (∑ i : Fin k, (6 * g i - 6) = 3 * ∑ i : Fin k, (2 * g i - 2)) ∧ ((∑ i : Fin k, (6 * g i - 6) : ℤ) = -3 * ∑ i : Fin k, (2 - 2 * (g i : ℤ))) ∧ (∀ i, 6 ≤ 6 * g i - 6 ∧ 3 ≤ 3 * g i - 3)) := by sorry

end OMA.S_mo_377815

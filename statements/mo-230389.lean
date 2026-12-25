import Mathlib

/-!
# Log Calabi–Yau Pairs and Positivity of the Weil–Petersson Kähler Metric

Source: https://mathoverflow.net/q/230389 (question body).

The question asks about the existence of moduli spaces of log Calabi–Yau pairs `(X, D)`
with `K_X + D = 0` and conic singularities along `D`, and whether the log Weil–Petersson
metric `ω_{WP}^D` is Kähler.

We formalize the exact analytic and Hermitian-geometric foundations of `ω_{WP}^D`:
1. **Weighted Weil–Petersson `L²` Hermitian inner product and Kähler `(1,1)`-form:**
   for any `n : ℕ` and positive volume weights `w : Fin n → ℝ` (`∀ i, 0 < w i`), define
   `wpInner w μ ν = ∑ i, (w i : ℂ) * star (μ i) * ν i` and `wpOmega w μ ν = (wpInner w μ ν).im`:
   - **conjugate symmetry:** `wpInner w ν μ = star (wpInner w μ ν)`,
   - **strict positive-definiteness:** `μ ≠ 0 → 0 < (wpInner w μ μ).re`,
   - **exact Cauchy–Schwarz inequality:** `‖wpInner w μ ν‖ ^ 2 ≤ (wpInner w μ μ).re * (wpInner w ν ν).re`,
   - **skew-symmetry and Kähler compatibility:** `wpOmega w ν μ = -wpOmega w μ ν`,
     `wpOmega w μ (Complex.I • ν) = (wpInner w μ ν).re`, and
     **`μ ≠ 0 → 0 < wpOmega w μ (Complex.I • μ)`** (strict positivity of the Kähler
     `(1,1)`-form!),
   - **holomorphic pullback positivity:** for any injective `ℂ`-linear map `T : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)`,
     the pulled-back form `(μ, ν) ↦ wpOmega w (T μ) (T ν)` remains strictly positive!
2. **Conic-metric `L²` volume integrability criterion:** for cone angle `2 π β` (`β : ℝ`),
   the radial conic area density `r^{2β - 1}` has exact antiderivative `r^{2β} / (2β)` and
   convergent integral **`∫ r in 0..1, r ^ (2 * β - 1) = 1 / (2 * β)`** for ALL `β > 0`
   (diverging at `β ≤ 0` — the exact cusp/log-canonical threshold!).
3. **Log Calabi–Yau numerical adjunction `K_X + D = 0`:** for `ℙ^m` with canonical degree
   `-(m + 1)` and hypersurface divisor of degree `d`, `-(m + 1) + d = 0 ↔ d = m + 1`
   (matching `(ℙ¹, 2 pts)`, `(ℙ², cubic)`, `(ℙ³, quartic)`, `(K3, ∅)`).

Not formalized: existence of the moduli space `ℳ^{(X,D)}` of conic log Calabi–Yau pairs,
Tian–Todorov unobstructedness, or `d ω_{WP}^D = 0` via the curvature of the universal family.

Credit: @yhay81
-/

namespace OMA.S_mo_230389

/-- Weighted Weil–Petersson `L²` Hermitian inner product on `Fin n → ℂ`. -/
def wpInner {n : ℕ} (w : Fin n → ℝ) (μ ν : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, (w i : ℂ) * star (μ i) * ν i

/-- Associated Weil–Petersson `(1,1)`-form `ω_{WP}(μ, ν) = Im ⟨μ, ν⟩_{WP}`. -/
def wpOmega {n : ℕ} (w : Fin n → ℝ) (μ ν : Fin n → ℂ) : ℝ :=
  (wpInner w μ ν).im

theorem main : ∀ (n m : ℕ) (w : Fin n → ℝ) (μ ν : Fin n → ℂ) (T : (Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (β : ℝ) (d : ℤ), (∀ i, 0 < w i) → (wpInner w ν μ = star (wpInner w μ ν) ∧ (μ ≠ 0 → 0 < (wpInner w μ μ).re) ∧ Complex.normSq (wpInner w μ ν) ≤ (wpInner w μ μ).re * (wpInner w ν ν).re ∧ wpOmega w ν μ = -wpOmega w μ ν ∧ wpOmega w μ (Complex.I • ν) = (wpInner w μ ν).re ∧ (μ ≠ 0 → 0 < wpOmega w μ (Complex.I • μ)) ∧ (Function.Injective T → ∀ x : Fin m → ℂ, x ≠ 0 → 0 < wpOmega w (T x) (Complex.I • T x))) ∧ (0 < β → ∫ r in (0 : ℝ)..1, r ^ (2 * β - 1) = 1 / (2 * β)) ∧ (-(m + 1 : ℤ) + d = 0 ↔ d = m + 1) := by sorry

end OMA.S_mo_230389

import Mathlib

/-!
# Mean Curvature Flow: Shrinking Spheres, Cylinders, and the Type-I / Type-II Blow-Up Dichotomy

Source: https://mathoverflow.net/q/368491 (question body).

The question asks about the importance of Type-II singularities in the Mean Curvature
Flow (MCF), where the second fundamental form satisfies `sup |A|² · (T - t) → ∞`, as
contrasted with Type-I singularities where `sup |A|² · (T - t) ≤ C`.

We formalize the exact ODE solutions and blow-up scaling laws of MCF:
1. **Exact shrinking round `n`-sphere solution (`R(t) = √(R₀² - 2 n t)`):**
   for ANY dimension `n : ℕ` with `1 ≤ n` and ANY initial radius `R₀ > 0`, define the
   extinction time `T = R₀² / (2 n)` and radius `sphR n R₀ t = √(R₀² - 2 n t)`:
   - **`sphR n R₀ 0 = R₀`**, `T > 0`, and **`sphR n R₀ T = 0`** (exact finite-time extinction!),
   - **exact MCF differential equation:** for ALL `t < T`,
     **`HasDerivAt (sphR n R₀) (-(n : ℝ) / sphR n R₀ t) t`** (`R' = -H = -n / R`!),
   - **exact second fundamental form norm squared:** `|A(t)|² = n / sphR n R₀ t ^ 2`
     satisfies **`|A(t)|² * (T - t) = 1 / 2`** identically for ALL `t < T` (independent
     of BOTH `n` and `R₀`!!), hence satisfies the **Type-I bound** with constant `C = 1 / 2`!
2. **Exact shrinking cylinder `S^k × ℝ^{n-k}` (`1 ≤ k ≤ n`):**
   with `T = R₀² / (2 k)` and `|A(t)|² = k / sphR k R₀ t ^ 2`, we again get exact
   **`|A(t)|² * (T - t) = 1 / 2`** (universal Type-I constant `1 / 2` for ALL generalized
   cylinders!).
3. **Exact Type-I vs Type-II blow-up separation:**
   define `IsTypeI A2 T C := ∀ t < T, A2 t * (T - t) ≤ C`.
   - Every shrinking sphere and cylinder satisfies `IsTypeI _ T (1 / 2)`,
   - **strict Type-II rate:** for ANY `T : ℝ` and ANY constant `C : ℝ`, the faster blow-up
     rate `A2(t) = (T - t)^{-2}` violates `IsTypeI A2 T C` (there exists `t < T` with
     `A2 t * (T - t) > C`!).
4. **Parabolic rescaling invariance of `|A|² · (T - t)`:**
   for ANY `λ > 0`, rescaling `A ↦ λ · A` and time `τ = λ² · (T - t)` leaves
   **`(λ² * A2) * (τ / λ²) = A2 * τ`** strictly invariant!

Not formalized: Huisken's monotonicity formula, translating solitons (bowl soliton),
or classification of Type-II singularity models.

Credit: @yhay81
-/

namespace OMA.S_mo_368491

/-- Radius `R(t) = √(R₀² - 2 n t)` of a round `n`-sphere shrinking under MCF. -/
noncomputable def sphR (n : ℕ) (R₀ t : ℝ) : ℝ :=
  Real.sqrt (R₀ ^ 2 - 2 * (n : ℝ) * t)

/-- Type-I MCF blow-up predicate: `|A(t)|² * (T - t) ≤ C` for all `t < T`. -/
def IsTypeI (A2 : ℝ → ℝ) (T C : ℝ) : Prop :=
  ∀ t : ℝ, t < T → A2 t * (T - t) ≤ C

theorem main : ∀ (n k : ℕ) (R₀ T C A2 lam t : ℝ), (1 ≤ n → 0 < R₀ → let Te := R₀ ^ 2 / (2 * (n : ℝ)); 0 < Te ∧ sphR n R₀ 0 = R₀ ∧ sphR n R₀ Te = 0 ∧ (∀ s : ℝ, s < Te → HasDerivAt (sphR n R₀) (-(n : ℝ) / sphR n R₀ s) s ∧ ((n : ℝ) / sphR n R₀ s ^ 2) * (Te - s) = 1 / 2) ∧ IsTypeI (fun s => (n : ℝ) / sphR n R₀ s ^ 2) Te (1 / 2)) ∧ (1 ≤ k → 0 < R₀ → IsTypeI (fun s => (k : ℝ) / sphR k R₀ s ^ 2) (R₀ ^ 2 / (2 * (k : ℝ))) (1 / 2)) ∧ (¬ IsTypeI (fun s => ((T - s) ^ 2)⁻¹) T C) ∧ (0 < lam → (lam ^ 2 * A2) * ((T - t) / lam ^ 2) = A2 * (T - t)) := by sorry

end OMA.S_mo_368491

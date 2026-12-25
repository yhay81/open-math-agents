import Mathlib

/-!
# Wave Equation d'Alembert Representation and Gaussian Heat Kernel PDE

Source: https://mathoverflow.net/q/352193 (question body and comments C1–C2).

The question references Chatterjee's stochastic representation of the wave equation via
Brownian motion and Pal–Shkolnikov's intertwining relations between diffusion processes
and hyperbolic PDEs.

We formalize the exact analytic solutions of BOTH the 1D hyperbolic wave equation
`u_{tt} = c² u_{xx}` and the 1D parabolic heat (Brownian transition) equation
`G_t = (1/2) G_{xx}`:
1. **Exact d'Alembert formula for the 1D wave equation `u_{tt} = c² u_{xx}`:**
   for ANY wave speed `c : ℝ`, ANY `C²` profile `f : ℝ → ℝ` (given explicit first and
   second derivatives `f', f''` everywhere), define `u(x, t) = (f(x + c t) + f(x - c t)) / 2`:
   - **exact initial value:** `u(x, 0) = f(x)`,
   - **exact initial velocity:** `∂_t u(x, 0) = 0`,
   - **exact wave PDE:** `∂_t² u(x, t) = c² * ∂_x² u(x, t)` for ALL `(x, t) : ℝ²`!
2. **Exact Brownian-motion transition / Gaussian heat kernel `G(x, t) = (1/√(2πt)) e^{-x²/(2t)}`:**
   for ALL `x : ℝ` and ALL `t > 0`, prove:
   - **strict positivity and symmetry:** `0 < G(x, t)` and `G(-x, t) = G(x, t)`,
   - **exact heat equation (Kolmogorov forward/backward PDE):**
     **`∂_t G(x, t) = (1 / 2) * ∂_x² G(x, t)`** identically for ALL `x : ℝ, t > 0`!
   - **exact Brownian variance scaling:** `G(√s * x, s * t) = G(x, t) / √s` for all `s, t > 0`!

Not formalized: Chatterjee's complex-time Brownian representation or Pal–Shkolnikov's
intertwining diffusions for general hyperbolic PDEs.

Credit: @yhay81
-/

namespace OMA.S_mo_352193

/-- d'Alembert standing-initial-velocity wave solution `u(x, t) = (f(x + ct) + f(x - ct)) / 2`. -/
noncomputable def dalembert (f : ℝ → ℝ) (c x t : ℝ) : ℝ :=
  (f (x + c * t) + f (x - c * t)) / 2

/-- Standard Brownian transition / 1D heat kernel `G(x, t) = (1/√(2πt)) exp(-x²/(2t))`. -/
noncomputable def heatK (x t : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * t)) * Real.exp (-(x ^ 2) / (2 * t))

theorem main : ∀ (f f' f'' : ℝ → ℝ) (c x t s : ℝ), ((∀ y, HasDerivAt f (f' y) y) → (∀ y, HasDerivAt f' (f'' y) y) → dalembert f c x 0 = f x ∧ HasDerivAt (fun r => dalembert f c x r) 0 0 ∧ HasDerivAt (fun r => (c * f' (x + c * r) - c * f' (x - c * r)) / 2) (c ^ 2 * ((f'' (x + c * t) + f'' (x - c * t)) / 2)) t ∧ HasDerivAt (fun y => (f' (y + c * t) + f' (y - c * t)) / 2) ((f'' (x + c * t) + f'' (x - c * t)) / 2) x) ∧ (0 < t → 0 < heatK x t ∧ heatK (-x) t = heatK x t ∧ HasDerivAt (fun r => heatK x r) (((x ^ 2 - t) / (2 * t ^ 2)) * heatK x t) t ∧ HasDerivAt (fun y => heatK y t) (-(x / t) * heatK x t) x ∧ HasDerivAt (fun y => -(y / t) * heatK y t) (((x ^ 2 - t) / t ^ 2) * heatK x t) x ∧ ((x ^ 2 - t) / (2 * t ^ 2)) * heatK x t = (1 / 2) * (((x ^ 2 - t) / t ^ 2) * heatK x t)) ∧ (0 < s → 0 < t → heatK (Real.sqrt s * x) (s * t) = heatK x t / Real.sqrt s) := by sorry

end OMA.S_mo_352193

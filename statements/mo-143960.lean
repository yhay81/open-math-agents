import Mathlib

/-!
# 2D CFT Stress-Energy Tensor: Symmetry, Tracelessness, Conservation, and Holomorphicity

Source: https://mathoverflow.net/q/143960 (question body and comments C1–C5).

The question asks for a rigorous proof that in a 2D quantum field theory, a stress-energy
tensor `T` that is symmetric, traceless, and conserved (holomorphic) implies conformal
invariance. The fundamental mathematical core of this argument in 2D Euclidean space `ℝ²`
is the equivalence between (symmetry + tracelessness + conservation) of a `2 × 2` tensor
field `T = [[Txx, Txy], [Tyx, Tyy]]` and the **Cauchy–Riemann equations** for the complex
component `T_{zz} = (Txx - Tyy)/2 - i Txy`, together with **divergence-free conformal
Noether currents** `J = T · ε` for every holomorphic (conformal Killing) vector field `ε`.

We formalize:
1. **Cauchy–Riemann equivalence in 2D:** given pointwise partial derivatives
   `ux, uy, vx, vy, wx, wy` of `Txx, Txy, Tyy : ℝ × ℝ → ℝ` at `(x, y)` (defined via
   Mathlib `HasDerivAt`), symmetry (`Txy = Tyx`), tracelessness (`Txx + Tyy = 0`), and
   conservation (`ux + vy = 0`, `vx + wy = 0`) imply the exact **Cauchy–Riemann equations**
   `ux = (-v)_y` and `uy = -(-v)_x` for `u = Txx, -v = -Txy`, i.e., `T_{zz} = Txx - i Txy`
   satisfies `∂_x T_{zz} + i ∂_y T_{zz} = 0`!
2. **Conserved conformal Noether current (conformal Killing vector fields):** for any
   2D vector field `ε = (a, b)` satisfying the conformal Killing / Cauchy–Riemann equations
   `ax = by, ay = -bx`, the energy-momentum current
   `J = (a * Txx + b * Txy, a * Tyx + b * Tyy)` is **identically divergence-free**:
   `∂_x J₁ + ∂_y J₂ = 0` (by the product rule via `HasDerivAt`!).
3. **Explicit non-trivial holomorphic realization:** `T(x, y) = [[x² - y², -2xy], [-2xy, y² - x²]]`
   (corresponding to `T_{zz}(z) = z²`) is symmetric, traceless, and satisfies `HasDerivAt`
   conservation at **every** `(x, y) ∈ ℝ²`!
4. **Necessity of tracelessness (counterexample):** the constant identity tensor
   `T = [[1, 0], [0, 1]]` is symmetric and conserved everywhere on `ℝ²`, yet violates
   tracelessness (`Txx + Tyy = 2 ≠ 0`) and fails to give a divergence-free current for
   the scaling Killing field `ε(x, y) = (x, y)` (`div J = 2 ≠ 0`!).

Not formalized: constructive QFT / Osterwalder–Schrader axioms, operator product expansions,
or Virasoro central-charge anomalies (`c = ∞` counterexample noted in comment C1).

Credit: @yhay81
-/

namespace OMA.S_mo_143960

/-- Complex component `T_{zz} = ((Txx - Tyy)/2) - i * Txy` of a 2D stress-energy tensor. -/
noncomputable def Tzz (Txx Txy Tyy : ℝ) : ℂ :=
  ⟨(Txx - Tyy) / 2, -Txy⟩

theorem main : ∀ (Txx Txy Tyx Tyy : ℝ × ℝ → ℝ) (x y ux uy vx vy wx wy a b ax ay bx by_ : ℝ), (HasDerivAt (fun t => Txx (x + t, y)) ux 0 → HasDerivAt (fun t => Txx (x, y + t)) uy 0 → HasDerivAt (fun t => Txy (x + t, y)) vx 0 → HasDerivAt (fun t => Txy (x, y + t)) vy 0 → HasDerivAt (fun t => Tyy (x + t, y)) wx 0 → HasDerivAt (fun t => Tyy (x, y + t)) wy 0 → (∀ p, Txy p = Tyx p) → (∀ p, Txx p + Tyy p = 0) → ux + vy = 0 → vx + wy = 0 → ux = -vy ∧ uy = vx ∧ (⟨ux, -vx⟩ : ℂ) + Complex.I * ⟨uy, -vy⟩ = 0 ∧ Tzz (Txx (x, y)) (Txy (x, y)) (Tyy (x, y)) = ⟨Txx (x, y), -Txy (x, y)⟩) ∧ (Txy (x, y) = Tyx (x, y) → Txx (x, y) + Tyy (x, y) = 0 → ux + vy = 0 → vx + wy = 0 → ax = by_ → ay = -bx → (ax * Txx (x, y) + a * ux + bx * Txy (x, y) + b * vx) + (ay * Tyx (x, y) + a * vy + by_ * Tyy (x, y) + b * wy) = 0) ∧ (HasDerivAt (fun t => (x + t) ^ 2 - y ^ 2) (2 * x) 0 ∧ HasDerivAt (fun t => x ^ 2 - (y + t) ^ 2) (-2 * y) 0 ∧ HasDerivAt (fun t => -2 * (x + t) * y) (-2 * y) 0 ∧ HasDerivAt (fun t => -2 * x * (y + t)) (-2 * x) 0 ∧ (x ^ 2 - y ^ 2) + (y ^ 2 - x ^ 2) = 0 ∧ 2 * x + (-2 * x) = 0 ∧ (-2 * y) + 2 * y = 0) ∧ ((1 : ℝ) + 1 ≠ 0 ∧ (1 : ℝ) * 1 + 0 + 0 * 0 + 0 + (0 * 0 + 0 + 1 * 1 + 0) ≠ 0) := by sorry

end OMA.S_mo_143960

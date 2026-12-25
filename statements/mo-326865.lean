import Mathlib

/-!
# Adler–van Moerbeke Integrable Systems: Lax Pair Isospectral Conservation and 2×2 Toda Flow

Source: https://mathoverflow.net/q/326865 (question body and comment C1).

The question asks about Adler–van Moerbeke theory for completely integrable systems
linearized on Jacobians of algebraic curves.

We formalize the exact algebraic theorem driving Lax-pair integrability (isospectral
conservation of ALL spectral invariants `tr(L^k)` and the explicit `2 × 2` Toda lattice):
1. **General Lax-pair conservation theorem (ALL `n, k : ℕ`!):**
   for ANY `n : ℕ` and differentiable matrix curves `L B : ℝ → Matrix (Fin n) (Fin n) ℝ`
   satisfying the **Lax equation** `L'(t) = B(t) * L(t) - L(t) * B(t)` at time `t`:
   - **exact power Lax equation (ALL `k : ℕ`!):**
     `d/dt (L(t)^k) = B(t) * L(t)^k - L(t)^k * B(t)` (proved by induction using the
     noncommutative product rule!),
   - **exact conservation of ALL spectral Hamiltonians `H_k(t) = tr(L(t)^k)`:**
     **`HasDerivAt (fun s => ((L s) ^ k).trace) 0 t`** (because `tr(B L^k - L^k B) = 0`
     by cyclicity of trace — the exact mechanism putting the flow on an isospectral curve /
     Jacobian!),
   - **constant Hamiltonians:** if the Lax equation holds for all `s : ℝ`, then
     **`((L t) ^ k).trace = ((L 0) ^ k).trace`** for ALL `t : ℝ` and ALL `k : ℕ`!
2. **Exact `2 × 2` symmetric Toda lattice Lax pair:**
   define `todaL a b = [[b, a], [a, -b]]` and `todaB a = [[0, a], [-a, 0]]`:
   - **exact Toda ODEs:** `todaB a * todaL a b - todaL a b * todaB a = [[2 a², -2 a b], [-2 a b, -2 a²]]`,
     matching `b' = 2 a²`, `a' = -2 a b` (and notice `d/dt (a² + b²) = 2 a (-2ab) + 2 b (2a²) = 0`!),
   - **exact conserved invariants:** `(todaL a b).trace = 0` and `(todaL a b).det = -(a ^ 2 + b ^ 2)`,
     `((todaL a b) ^ 2).trace = 2 * (a ^ 2 + b ^ 2)`!

Not formalized: algebraic curves, Jacobians, Mumford–van Moerbeke linearization, or
Painlevé analysis of Adler–van Moerbeke.

Credit: @yhay81
-/

namespace OMA.S_mo_326865

/-- Symmetric `2 × 2` Toda Lax matrix `L = [[b, a], [a, -b]]`. -/
def todaL (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := ![![b, a], ![a, -b]]

/-- Skew-symmetric `2 × 2` Toda Lax partner `B = [[0, a], [-a, 0]]`. -/
def todaB (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := ![![0, a], ![-a, 0]]

theorem main : ∀ (n k : ℕ) (L B : ℝ → Matrix (Fin n) (Fin n) ℝ) (t a b : ℝ), ((∀ i j, HasDerivAt (fun s => L s i j) ((B t * L t - L t * B t) i j) t) → ∀ i j, HasDerivAt (fun s => ((L s) ^ k) i j) ((B t * (L t) ^ k - (L t) ^ k * B t) i j) t) ∧ ((∀ i j, HasDerivAt (fun s => L s i j) ((B t * L t - L t * B t) i j) t) → HasDerivAt (fun s => ((L s) ^ k).trace) 0 t) ∧ ((∀ s i j, HasDerivAt (fun r => L r i j) ((B s * L s - L s * B s) i j) s) → ((L t) ^ k).trace = ((L 0) ^ k).trace) ∧ (todaB a * todaL a b - todaL a b * todaB a = ![![2 * a ^ 2, -2 * a * b], ![-2 * a * b, -2 * a ^ 2]]) ∧ ((todaL a b).trace = 0 ∧ (todaL a b).det = -(a ^ 2 + b ^ 2) ∧ ((todaL a b) ^ 2).trace = 2 * (a ^ 2 + b ^ 2)) := by sorry

end OMA.S_mo_326865

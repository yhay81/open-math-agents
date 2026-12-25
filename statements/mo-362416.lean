import Mathlib

/-!
# Floer / Morse Action Monotonicity, Periodic-Orbit Obstruction, and Action Filtration

Source: https://mathoverflow.net/q/362416 (question body and comments).

The question asks for a roadmap to Floer homotopy theory (building a spectrum
from moduli spaces of Floer / Morse flow lines) and mentions Hamiltonian and
Lagrangian Floer theory.

We formalize the three exact analytic and algebraic foundations of Morse-Floer
gradient flow complexes:
1. Action monotonicity along negative gradient trajectories: if `u : ℝ → ℝ`
   satisfies `HasDerivAt u (-g s) s` with `g s ≥ 0` (modeling
   `d/ds 𝒜(u(s)) = -∑ i, (grad 𝒜(u(s))_i)^2 ≤ 0`), then `u` is antitone
   (`s ≤ t → u t ≤ u s`).
2. Periodic-trajectory obstruction: if `u` is antitone and periodic of period
   `T > 0` (`u (t + T) = u t` for all `t`), then `u` is constant; and if
   moreover `HasDerivAt u (-‖v s‖²) s` for a vector `v s : Fin n → ℝ`, then
   `v s = 0` for every `s` (every periodic Floer/Morse orbit is stationary!).
3. Action-filtered Floer/Morse boundary operator: given an integer matrix
   `d : Matrix (Fin n) (Fin n) ℤ` representing a differential (`d * d = 0`)
   that strictly decreases an action functional `act : Fin n → ℝ`
   (`d i j ≠ 0 → act i < act j`), we have:
   - `d` is nilpotent (`(d.mulVecLin) (d.mulVecLin x) = 0`),
   - for every threshold `c : ℝ`, the sublevel subspace
     `{ x : Fin n → ℤ | ∀ i, c < act i → x i = 0 }` is preserved by `d.mulVec`.

Not stated: infinite-dimensional Floer moduli spaces, Cohen-Jones-Segal flow
categories, spectra, and Abouzaid-Kragh nearby Lagrangians.

Credit: @yhay81
-/

namespace OMA.S_mo_362416

theorem main : (∀ (n : ℕ) (A : ℝ → ℝ) (v : ℝ → Fin n → ℝ), (∀ s : ℝ, HasDerivAt A (-(∑ i : Fin n, v s i ^ 2)) s) → Antitone A ∧ (∀ T : ℝ, 0 < T → (∀ s : ℝ, A (s + T) = A s) → (∀ s t : ℝ, A s = A t) ∧ (∀ s : ℝ, v s = 0))) ∧ (∀ (n : ℕ) (d : Matrix (Fin n) (Fin n) ℤ) (act : Fin n → ℝ), d * d = 0 → (∀ i j : Fin n, d i j ≠ 0 → act i < act j) → (∀ x : Fin n → ℤ, d.mulVec (d.mulVec x) = 0) ∧ (∀ (c : ℝ) (x : Fin n → ℤ), (∀ i : Fin n, c < act i → x i = 0) → (∀ i : Fin n, c < act i → d.mulVec x i = 0))) := by sorry

end OMA.S_mo_362416

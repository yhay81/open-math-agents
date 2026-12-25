import Mathlib

/-!
# Connected-Sum Gluing of Curves: Arithmetic Genus and Euler Characteristic

Source: https://mathoverflow.net/questions/336389 (question body on gluing
curves `C₁, C₂` of genera `g₁, g₂` to form a curve of genus `g₁ + g₂`).

1. Dual-graph arithmetic genus formula: for `k ≥ 1` smooth connected curves of
   genera `g : Fin k → ℕ` glued along `e` nodes whose dual graph is connected
   (`k - 1 ≤ e`), the arithmetic genus `p_a := (∑ i, g i) + e - (k - 1)` satisfies:
   - `∑ i, g i ≤ p_a`, with equality iff the dual graph is a tree (`e = k - 1`).
   - Binary gluing (`k = 2`, `e = 1`): `p_a = g₁ + g₂`.
   - Self-gluing (`k = 1`, `e = 1`): `p_a = g₁ + 1`.
2. Topological Euler characteristic of the connected sum `C₁ # C₂`:
   using `χ(Σ_g) = 2 - 2g`, removing a disk from each curve and gluing along the
   boundary circle satisfies `(2 - 2g₁ - 1) + (2 - 2g₂ - 1) = 2 - 2(g₁ + g₂)`
   (in `ℤ`, for all `g₁, g₂ : ℕ`).

What is not formalized: smoothing nodal curves in flat projective families or
inductive Brill–Noether proofs via degeneration.

Credit: @yhay81
-/

namespace OMA.S_mo_336389

theorem main : (∀ (k e : ℕ) (g : Fin k → ℕ), 1 ≤ k → k - 1 ≤ e → let pa : ℕ := (∑ i, g i) + e - (k - 1); (∑ i, g i) ≤ pa ∧ (pa = ∑ i, g i ↔ e = k - 1)) ∧ (∀ g₁ g₂ : ℕ, g₁ + g₂ + 1 - (2 - 1) = g₁ + g₂ ∧ g₁ + 1 - (1 - 1) = g₁ + 1 ∧ ((2 : ℤ) - 2 * g₁ - 1) + ((2 : ℤ) - 2 * g₂ - 1) = 2 - 2 * ((g₁ : ℤ) + g₂)) := by sorry

end OMA.S_mo_336389

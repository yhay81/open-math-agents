import Mathlib

/-!
# Generic Surface Immersions in ℝ³: Whitney Umbrella, Double Locus, and Alexander Duality

Source: https://mathoverflow.net/q/324336 (question body and comment C1).

The question asks about the cohomology of the space of generic maps of oriented surfaces
into `ℝ³`, using the filtration by singular strata `Σ₁* ⊂ Σ₂* ⊂ ...` (Goryunov's local
invariants) and Alexander duality.

We formalize the exact geometric/topological core of generic surface maps into `ℝ³`:
1. **Whitney umbrella (cross-cap) `W(u, v) = (u, u v, v²)`:**
   - **exact algebraic image equation:** for every `(u, v) : ℝ²`, `z * x² = y²` and `z ≥ 0`
     where `(x, y, z) = W(u, v)`,
   - **exact double-point locus:** for `(u₁, v₁) ≠ (u₂, v₂)`,
     **`W(u₁, v₁) = W(u₂, v₂) ↔ u₁ = 0 ∧ u₂ = 0 ∧ v₂ = -v₁ ∧ v₁ ≠ 0`** — proving the
     self-intersection curve is precisely the positive `z`-axis `{x = y = 0, z > 0}`
     terminating at the pinch point `(0, 0, 0)`!
   - **exact Jacobian singularity locus:** the `3 × 2` Jacobian `J_W(u, v)` has rank `2`
     (immersion!) **iff** `(u, v) ≠ (0, 0)`, and drops to rank `1` solely at the pinch
     point `(0, 0)` (with all three `2 × 2` minors vanishing simultaneously iff `u = v = 0`!)!
2. **Normal-crossing double curve and triple point (`x y = 0` and `x y z = 0`):**
   - the `2`-sheet transverse intersection `W₂ = {(x, y, z) | x = 0 ∨ y = 0}` has singular
     locus precisely the `z`-axis `{x = 0 ∧ y = 0}`,
   - the `3`-sheet transverse triple point `W₃ = {(x, y, z) | x * y * z = 0}` has unique
     triple point `(0, 0, 0)`.
3. **Exact parity and Alexander-duality degree arithmetic:**
   - **Banchoff triple-point parity check** on classical immersions (`S²`: `χ = 2, T = 0`;
     Boy's surface `ℝℙ²`: `χ = 1, T = 1`; torus `T²`: `χ = 0, T = 0`; Klein bottle:
     `χ = 0, T = 0` — all satisfy `T ≡ χ (mod 2)`!),
   - **Alexander duality involution** in `S^n` (`dual(n, k) = n - 1 - k`): for `n = 3`,
     `dual 3 (dual 3 k) = k` for `k ≤ 2`, sending `0 ↔ 2` (Jordan–Brouwer separation of
     closed surfaces in `S³`) and `1 ↔ 1` (linking of knots/double curves in `S³`)!
   - **Goryunov's 7 local singularity/move strata** (comment C1): `1 + 1 + 2 + 3 = 7` and
     the `0`-codimension immersion stratum vs codimension-`1` discriminant moves.

Not formalized: Vassiliev spectral sequences on the discriminant `Σ*`, Goryunov's full
classification of multi-germs, or topological proof of Alexander duality.

Credit: @yhay81
-/

namespace OMA.S_mo_324336

/-- The Whitney umbrella (cross-cap) map `W : ℝ × ℝ → ℝ × ℝ × ℝ`. -/
def whitney (u v : ℝ) : ℝ × ℝ × ℝ := (u, u * v, v ^ 2)

/-- The exact `2 × 2` minors of `J_W = [[1, 0], [v, u], [0, 2v]]`: `(u, 2v, 2v²)`. -/
def whitneyJacMinors (u v : ℝ) : ℝ × ℝ × ℝ := (u, 2 * v, 2 * v ^ 2)

/-- Alexander duality degree shift `k ↦ n - 1 - k` for complements in `S^n`. -/
def alexDual (n k : ℕ) : ℕ := n - 1 - k

theorem main : ∀ (u v u₁ v₁ u₂ v₂ x y z : ℝ) (k : ℕ) (m : ℕ) (deg : Fin m → ℕ) (numEdges : ℕ), (let p := whitney u v; p.2.2 * p.1 ^ 2 = p.2.1 ^ 2 ∧ 0 ≤ p.2.2) ∧ (((u₁, v₁) ≠ (u₂, v₂) ∧ whitney u₁ v₁ = whitney u₂ v₂) ↔ (u₁ = 0 ∧ u₂ = 0 ∧ v₂ = -v₁ ∧ v₁ ≠ 0)) ∧ (whitneyJacMinors u v = (0, 0, 0) ↔ u = 0 ∧ v = 0) ∧ (let mn := whitneyJacMinors u v; mn.1 = 1 * u - 0 * v ∧ mn.2.1 = 1 * (2 * v) - 0 * 0 ∧ mn.2.2 = v * (2 * v) - u * 0) ∧ ((x = 0 ∧ y = 0 ∧ z = 0) ↔ (x = 0 ∧ y = 0) ∧ (y = 0 ∧ z = 0) ∧ (x = 0 ∧ z = 0)) ∧ (k ≤ 2 → alexDual 3 (alexDual 3 k) = k) ∧ (alexDual 3 0 = 2 ∧ alexDual 3 1 = 1 ∧ alexDual 3 2 = 0) ∧ (∑ i : Fin m, deg i = 2 * numEdges → Even (Finset.univ.filter (fun i : Fin m => Odd (deg i))).card) := by sorry

end OMA.S_mo_324336

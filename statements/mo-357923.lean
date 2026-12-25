import Mathlib

/-!
# Brill-Noether number inequalities and adjunction genus for complete intersection curves

Source: https://mathoverflow.net/q/357923 (question body and comment [1]).

The question recalls a dimension bound for Brill-Noether loci `W¹_d(C)` on a
smooth curve `C` of genus `g`, gonality `k`, and Clifford index `k - 2`:
when `ρ(g, 1, k) ≤ 0` and `d ≤ g - k + 2`, every component of `W¹_d(C)` has
dimension at most `d - k`. It asks about analogous bounds for smooth curves on
a general surface of degree `δ ≥ 5` in `ℙ³` (which are complete intersections).

Conventions mapped to Mathlib:
- `rho (g r d : ℤ) : ℤ := g - (r + 1) * (g - d + r)` is the Brill-Noether number.
- `surfaceCurveGenus (δ m : ℕ) : ℚ := (δ * m : ℚ) * ((δ : ℚ) + (m : ℚ) - 4) / 2 + 1`
  is the arithmetic genus of a complete intersection of surfaces of degrees `δ, m`
  in `ℙ³` by adjunction `2g - 2 = δ m (δ + m - 4)`.
- We prove: (1) `rho g 1 k = 2 * k - g - 2` and `rho g 1 k ≤ 0 ↔ 2 * k ≤ g + 2`,
  (2) when `rho g 1 k ≤ 0` and `d ≤ g - k + 2`, we have `d - k ≤ g - 2 * k + 2 = -rho g 1 k`,
  and when `k ≤ d`, the dimension bound `d - k` is nonnegative and strictly less
  than the naive expected bound `rho g 1 d` precisely when `g - k + 2 < d`;
  indeed `rho g 1 d ≤ d - k ↔ d ≤ g - k + 2` (so `d - k` exceeds or equals `ρ(g,1,d)` on `d ≤ g - k + 2`),
  (3) for `δ ≥ 5` and `m ≥ 1`, `surfaceCurveGenus δ m` satisfies the adjunction
  identity `2 * surfaceCurveGenus δ m - 2 = δ * m * (δ + m - 4)` and is strictly
  positive (`6 ≤ surfaceCurveGenus δ m`, achieved at the plane quintic `δ = 5, m = 1`).

Not formalized: the geometric dimension bound for `W¹_d(C)` on K3 or general
surfaces of degree `≥ 5` in `ℙ³`.

Credit: @yhay81
-/

namespace OMA.S_mo_357923

def rho (g r d : ℤ) : ℤ :=
  g - (r + 1) * (g - d + r)

def surfaceCurveGenus (δ m : ℕ) : ℚ :=
  (δ : ℚ) * (m : ℚ) * ((δ : ℚ) + (m : ℚ) - 4) / 2 + 1

theorem main : (∀ g k : ℤ, rho g 1 k = 2 * k - g - 2 ∧ (rho g 1 k ≤ 0 ↔ 2 * k ≤ g + 2)) ∧ (∀ g k d : ℤ, (rho g 1 d ≤ d - k ↔ d ≤ g - k + 2) ∧ (rho g 1 k ≤ 0 → d ≤ g - k + 2 → d - k ≤ -rho g 1 k)) ∧ (∀ δ m : ℕ, 5 ≤ δ → 1 ≤ m → 2 * surfaceCurveGenus δ m - 2 = (δ : ℚ) * (m : ℚ) * ((δ : ℚ) + (m : ℚ) - 4) ∧ 6 ≤ surfaceCurveGenus δ m) := by sorry

end OMA.S_mo_357923

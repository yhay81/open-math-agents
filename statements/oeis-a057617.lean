import Mathlib

/-!
# Kervaire–Milnor Order of the Subgroup `bP_{m+1} ≤ Θ_m` (OEIS A057617)

Source: https://oeis.org/A057617 (OEIS entry `oeis-a057617`).

For `m ≥ 1`, `a(m) = |bP_{m+1}|` is the order of the cyclic subgroup `bP_{m+1}` of the group
`Θ_m` of `h`-cobordism classes of oriented smooth homotopy `m`-spheres consisting of those
bounding parallelizable `(m+1)`-manifolds (Kervaire–Milnor 1963):
- `a(1) = 1` (unique smooth structure on `S¹`; the entry remarks on `a(1) = 1`),
- `a(2j) = 1` for all `j ≥ 1`, `a(3) = 1`,
- `a(4k+1) ∈ {1, 2}` (and for `m = 1, 5, 9, 13, 17`, `a(m) = 1, 1, 2, 1, 2`),
- for all `k ≥ 2`, `a(4k-1) = |bP_{4k}| = 2^{2k-2} (2^{2k-1} - 1) · numerator(4 |B_{2k}| / k)`
  where `B_n ∈ ℚ` is the `n`-th Bernoulli number defined by `B_0 = 1` and
  `∑_{j=0}^n C(n+1, j) B_j = 0` for `n ≥ 1`.

We formalize the exact Kervaire–Milnor arithmetic formula and its structural properties:
1. **Exact Bernoulli values from the defining recurrence** (`B_0 = 1`, `∑_{j=0}^n C(n+1, j) B_j = 0`):
   for any `B : ℕ → ℚ` satisfying this recurrence, `B 4 = -1/30`, `B 6 = 1/42`,
   `B 8 = -1/30`, `B 10 = 5/66`, and `B 12 = -691/2730`.
2. **Exact Kervaire–Milnor values of `|bP_{4k}|` for `k = 2, 3, 4, 5, 6` (`m = 7, 11, 15, 19, 23`):**
   `28, 992, 8128, 261632, 1448424448` (and the exceptional `k = 1` formula value is `2`,
   distinct from the geometric value `|bP_4| = 1`).
3. **Exact parity-doubling identity** (the factor `a_k ∈ {1, 2}` relating the two standard forms
   of the Kervaire–Milnor formula): for any `q : ℚ` with odd numerator and `q.den = 2 * d` (`d` odd)
   and any `k ≥ 1`, `(4 * |q| / k).num.natAbs = (if Even k then 1 else 2) * (|q| / k).num.natAbs`.
   (Consequently, `a_k = 2` for odd `k` multiplies `2^{2k-2}(2^{2k-1}-1)` by `2`, e.g.
   `bP_{12} = 2 · 496 = 992`!)
4. **Even perfect-number divisor sums for `bP_8 = 28` and `bP_{16} = 8128`:**
   `∑ d ∈ (28).divisors, d = 56` and `∑ d ∈ (8128).divisors, d = 16256` (while `bP_{12} = 992`
   is twice the perfect number `496`), and `2^{2k-2} (2^{2k-1} - 1) ∣ kmFormula B k` for all `k ≥ 2`.

Not formalized: differential topology, `h`-cobordism / surgery theory, the Poincaré conjecture,
von Staudt–Clausen for general `k`, or the Kervaire invariant one problem.

Credit: @yhay81
-/

namespace OMA.S_oeis_a057617

/-- The Kervaire–Milnor arithmetic formula `|bP_{4k}| = 2^{2k-2}(2^{2k-1}-1) · num(4|B_{2k}|/k)` (valid for `k ≥ 2`). -/
def kmFormula (B : ℕ → ℚ) (k : ℕ) : ℕ :=
  2 ^ (2 * k - 2) * (2 ^ (2 * k - 1) - 1) * (4 * |B (2 * k)| / (k : ℚ)).num.natAbs

/-- Defining Bernoulli recurrence: `B 0 = 1` and `∑_{j=0}^n C(n+1, j) B j = 0` for `n ≥ 1`. -/
def IsBernoulli (B : ℕ → ℚ) : Prop :=
  B 0 = 1 ∧ ∀ n : ℕ, 1 ≤ n → ∑ j ∈ Finset.range (n + 1), (Nat.choose (n + 1) j : ℚ) * B j = 0

theorem main : ∀ (B : ℕ → ℚ) (q : ℚ) (k d : ℕ), IsBernoulli B → (B 4 = -1 / 30 ∧ B 6 = 1 / 42 ∧ B 8 = -1 / 30 ∧ B 10 = 5 / 66 ∧ B 12 = -691 / 2730) ∧ (kmFormula B 2 = 28 ∧ kmFormula B 3 = 992 ∧ kmFormula B 4 = 8128 ∧ kmFormula B 5 = 261632 ∧ kmFormula B 6 = 1448424448 ∧ kmFormula B 1 = 2) ∧ (2 ≤ k → 2 ^ (2 * k - 2) * (2 ^ (2 * k - 1) - 1) ∣ kmFormula B k) ∧ (1 ≤ k → Odd q.num → q.den = 2 * d → Odd d → (4 * |q| / (k : ℚ)).num.natAbs = (if Even k then 1 else 2) * (|q| / (k : ℚ)).num.natAbs) ∧ (∑ x ∈ Nat.divisors 28, x = 56 ∧ ∑ x ∈ Nat.divisors 496, x = 992 ∧ ∑ x ∈ Nat.divisors 8128, x = 16256) := by sorry

end OMA.S_oeis_a057617

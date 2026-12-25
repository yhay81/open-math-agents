import Mathlib

/-!
# Adams / Adams–Novikov Spectral Sequence Bidegrees, β-Family, and Order-4 Extensions

Source: https://mathoverflow.net/q/436819 (question body).

The question asks about infinite families in the stable homotopy groups of spheres
(Mahowald's `η_j` family, Bruner's and Lin's families, and the Adams–Novikov `β`-family)
and whether Mahowald's elements have order `4` or `2`.

We formalize the exact spectral-sequence bidegree arithmetic and abelian extension theorems:
1. **Adams differential bidegree shift:** `d_r : E_r^{s, t} → E_r^{s + r, t + r - 1}` drops
   the homotopy stem `t - s` by **exactly `1`** for ALL `r : ℤ` and preserves the total
   Adams degree parity `(t + r - 1) - (s + r) = (t - s) - 1`.
2. **Mahowald `η_j` family detected by `h₁ h_j` (`p = 2`):** `|h_i| = (s, t) = (1, 2^i)`
   (stem `2^i - 1`), so `h₁ h_j` lies in filtration `s = 2`, internal degree `t = 2 + 2^j`,
   and exact stem **`t - s = 2^j`** (`16, 32, 64, 128` for `j = 4, 5, 6, 7`!).
3. **Adams–Novikov `β_t` family bidegrees:** at prime `p` and `t ≥ 1`, `β_t` lies in
   ANSS filtration `s = 2` and stem `betaStem p t = 2 * (p^2 - 1) * t - 2 * (p - 1) - 2`:
   - at `p = 2`: `betaStem 2 t = 6 * t - 4` (`2, 8, 14, 20` for `t = 1..4`, matching `β₄ = κ̄ ∈ π₂₀`!),
   - at `p = 3`: `betaStem 3 t = 16 * t - 6` (`10, 26, 42` for `t = 1..3`, matching `β₁ ∈ π₁₀`!),
   - exact **periodicity step**: `betaStem p (t + 1) = betaStem p t + 2 * (p^2 - 1)` for all `p, t ≥ 1`,
   - **strict parity:** `betaStem p t` is **even** for ALL primes `p` and `t ≥ 1`!
4. **Order-2 vs Order-4 hidden extension theorem:** in any additive abelian group `A`:
   - if `2 • x ≠ 0` and `4 • x = 0`, then **`addOrderOf x = 4`**,
   - if `addOrderOf x = 4` and `2 • y = 0` (indeterminacy in filtration `+1` of order `≤ 2`!),
     then **`addOrderOf (x + y) = 4`** (a hidden `2`-extension cannot be killed by adding an
     element of order `2`!),
   - conversely, in `ZMod 4`, `1` and `3` have order `4` while `2` has order `2`, and
     in `ZMod 2 × ZMod 2`, every nonzero element has order `2` (distinguishing `ℤ/4` from
     `ℤ/2 ⊕ ℤ/2`!).

Not formalized: Adams–Novikov `E₂`-page computation via `BP_* BP`-comodules or the
proof of existence/order of Mahowald's `η_j`, Bruner's, or Lin's elements.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_436819

/-- Adams–Novikov stem `t - s` of `β_t` at prime `p` (`t ≥ 1`). -/
def betaStem (p t : ℕ) : ℤ :=
  2 * ((p : ℤ) ^ 2 - 1) * (t : ℤ) - 2 * ((p : ℤ) - 1) - 2

/-- Adams stem `t - s` of `h₁ h_j` at `p = 2`. -/
def etaStem (j : ℕ) : ℤ :=
  ((2 + 2 ^ j : ℕ) : ℤ) - 2

theorem main : ∀ (s t r : ℤ) (p k j : ℕ) (A : Type u) [AddCommGroup A] (x y : A), ((t + r - 1) - (s + r) = (t - s) - 1) ∧ (etaStem j = (2 : ℤ) ^ j) ∧ (etaStem 4 = 16 ∧ etaStem 5 = 32 ∧ etaStem 6 = 64 ∧ etaStem 7 = 128) ∧ (betaStem 2 1 = 2 ∧ betaStem 2 2 = 8 ∧ betaStem 2 3 = 14 ∧ betaStem 2 4 = 20) ∧ (betaStem 3 1 = 10 ∧ betaStem 3 2 = 26 ∧ betaStem 3 3 = 42) ∧ (betaStem p (k + 1) = betaStem p k + 2 * ((p : ℤ) ^ 2 - 1)) ∧ (2 ∣ betaStem p k) ∧ (2 • x ≠ 0 → 4 • x = 0 → addOrderOf x = 4) ∧ (addOrderOf x = 4 → 2 • y = 0 → addOrderOf (x + y) = 4) ∧ (addOrderOf (1 : ZMod 4) = 4 ∧ addOrderOf (2 : ZMod 4) = 2 ∧ ∀ z : ZMod 2 × ZMod 2, 2 • z = 0) := by sorry

end OMA.S_mo_436819

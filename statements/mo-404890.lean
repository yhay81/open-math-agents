import Mathlib

/-!
# Toom's 2D NEC Majority Rule vs 1D Local Majority Rule Cellular Automata

Source: https://mathoverflow.net/q/404890 (question body and comment C1).

The question contrasts two-dimensional **Toom's rule** (a uniform cellular automaton
that fault-tolerantly stores one bit under biased noise because it erodes finite islands
of `1`s in a sea of `0`s) with one-dimensional local majority voting (which fails to
store a bit fault-tolerantly).

We formalize the exact deterministic eroder / non-eroder dichotomy on `ℤ²` and `ℤ`:
1. **Majority gate `maj3 : Bool → Bool → Bool → Bool`:**
   - **total symmetry** under all permutations of its three inputs,
   - **monotonicity** (`a ≤ a' → b ≤ b' → c ≤ c' → maj3 a b c ≤ maj3 a' b' c'`),
   - **unanimity** (`maj3 b b b = b`) and **bit-flip equivariance** (`maj3 (!a) (!b) (!c) = !maj3 a b c`).
2. **Toom's 2D NEC (North–East–Center) eroder theorem:**
   define `toomStep s (x, y) = maj3 (s (x, y)) (s (x, y + 1)) (s (x + 1, y))`.
   - **Invariance of any triangle** `T(L, B, R) = {(x, y) | L ≤ x ∧ B ≤ y ∧ x + y ≤ R}`:
     if `s` vanishes outside `T(L, B, R)`, then `toomStep s` vanishes outside
     **`T(L, B, R - 1)`** (the hypotenuse `x + y = R` shrinks strictly inward by `1` at
     every step, preserving `L` and `B`!)!
   - **Exact finite-time island extinction:** for ANY `t : ℕ`, `toomStep^[t] s` vanishes
     outside `T(L, B, R - t)` — hence for **`t > R - L - B`** (in particular
     `t = (R - L - B).toNat + 1`), **`toomStep^[t] s = fun _ => false`** identically!
   - **Exact monotone comparison:** `s ≤ s' → toomStep s ≤ toomStep s'`.
3. **1D local majority voting non-eroder obstruction:**
   define `maj1Step s x = maj3 (s (x - 1)) (s x) (s (x + 1))`.
   - **Stability of every block of length ≥ 2:** if `s` is `true` on `[a, b]` with
     `a < b`, then `maj1Step^[t] s` stays `true` on `[a, b]` for **ALL `t : ℕ`**!
   - **Exact fixed point `0^∞ 1^L 0^∞`:** for ANY `a < b`, the indicator of `[a, b]` is
     a **strict fixed point** of `maj1Step` (`maj1Step (ind [a, b]) = ind [a, b]`) — so
     1D majority voting NEVER erodes finite islands of size ≥ 2 (while a single isolated
     `1` at `a = b` IS erased in 1 step!).

Not formalized: Toom's Peierls contour argument under nonzero random noise or Gács's 1D
fault-tolerant cellular automaton.

Credit: @yhay81
-/

namespace OMA.S_mo_404890

/-- 3-input Boolean majority gate: `true` iff at least two inputs are `true`. -/
def maj3 (a b c : Bool) : Bool :=
  (a && b) || (b && c) || (a && c)

/-- One step of Toom's 2D NEC rule on `ℤ × ℤ → Bool`. -/
def toomStep (s : ℤ × ℤ → Bool) : ℤ × ℤ → Bool :=
  fun p => maj3 (s p) (s (p.1, p.2 + 1)) (s (p.1 + 1, p.2))

/-- One step of 1D nearest-neighbor majority voting on `ℤ → Bool`. -/
def maj1Step (s : ℤ → Bool) : ℤ → Bool :=
  fun x => maj3 (s (x - 1)) (s x) (s (x + 1))

/-- Indicator configuration of the discrete interval `[a, b] ⊆ ℤ`. -/
def segInd (a b : ℤ) : ℤ → Bool :=
  fun x => decide (a ≤ x ∧ x ≤ b)

/-- Configuration `s` vanishes outside the triangle `L ≤ x, B ≤ y, x + y ≤ R`. -/
def suppInTri (s : ℤ × ℤ → Bool) (L B R : ℤ) : Prop :=
  ∀ p : ℤ × ℤ, s p = true → L ≤ p.1 ∧ B ≤ p.2 ∧ p.1 + p.2 ≤ R

theorem main : ∀ (a b c a' b' c' : Bool) (s s' : ℤ × ℤ → Bool) (u : ℤ → Bool) (L B R : ℤ) (t : ℕ) (p q : ℤ), (maj3 a b c = maj3 b a c ∧ maj3 a b c = maj3 a c b ∧ maj3 a a a = a ∧ maj3 (!a) (!b) (!c) = !maj3 a b c) ∧ ((a = true → a' = true) → (b = true → b' = true) → (c = true → c' = true) → maj3 a b c = true → maj3 a' b' c' = true) ∧ (suppInTri s L B R → suppInTri (toomStep^[t] s) L B (R - t)) ∧ (suppInTri s L B R → R - L - B < t → toomStep^[t] s = fun _ => false) ∧ ((∀ x, s x = true → s' x = true) → ∀ x, toomStep s x = true → toomStep s' x = true) ∧ (p < q → (∀ x, p ≤ x → x ≤ q → u x = true) → ∀ x, p ≤ x → x ≤ q → maj1Step^[t] u x = true) ∧ (p < q → maj1Step (segInd p q) = segInd p q) ∧ (maj1Step (segInd p p) = fun _ => false) := by sorry

end OMA.S_mo_404890

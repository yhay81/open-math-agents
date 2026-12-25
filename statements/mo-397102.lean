import Mathlib

/-!
# Reidemeister Moves, Fox 3-Coloring Invariance, Writhe, and Unknotting Bound Comparison

Source: https://mathoverflow.net/q/397102 (question body and comments C1–C6).

The question asks about progress since Hass and Lagarias (2001) on upper bounds for the
number of Reidemeister moves needed to unknot an unknot diagram of `n` crossings (comments
C1/C6 cite Lackenby's polynomial upper bound `O(n¹¹)` improving Hass–Lagarias's
exponential bound `2^{c n}`).

We formalize the exact combinatorial invariants of Reidemeister moves `R1, R2, R3`:
1. **Crossing-number and writhe behavior under Reidemeister moves:**
   - **R1** changes crossing count by `±1` and writhe by `±1` (so writhe is NOT an
     ambient isotopy invariant, only a regular isotopy invariant!),
   - **R2** changes crossing count by `±2` and preserves writhe (`+1 + (-1) = 0`),
   - **R3** preserves both crossing count (`Δc = 0`) and writhe (`Δw = 0`),
   - hence **every `R2`/`R3` sequence preserves writhe** and **every Reidemeister move
     changes `c` by at most `2`**, so any diagram of `n` crossings requires **`≥ n / 2`**
     moves to reach the `0`-crossing unknot diagram!
2. **Exact Fox `3`-coloring invariance under ALL three Reidemeister moves `R1, R2, R3`:**
   a Fox `p`-coloring (`p = 3`, `ZMod 3`) requires `2 b = a + c` at every crossing with
   over-strand `b` and under-strands `a, c`:
   - **R1 invariance:** if `b = a`, then `2 b = a + c ↔ c = b` (exact unique extension!),
   - **R2 invariance:** passing strand `a` under strand `b` twice (`c = 2b - a`, then
     `d = 2b - c`) returns **`d = a` identically** for ALL `a, b : ZMod p` (for EVERY
     modulus `p`, not just `3`!),
   - **R3 invariance (Yang–Baxter / quandle self-distributivity!):** the Fox color map
     `tri(b, a) = 2 * b - a` is a **Kei (involutive quandle)** on ANY `ZMod p` (in fact
     ANY commutative ring `R`!):
     - **idempotence (R1):** `tri a a = a`,
     - **involution (R2):** `tri b (tri b a) = a`,
     - **self-distributivity (R3):** `tri c (tri b a) = tri (tri c b) (tri c a)`!!
   - **Nontrivial trefoil coloring witness:** `(0, 1, 2) : ZMod 3` is a valid
     non-monochromatic Fox `3`-coloring (`tri 0 1 = 2`, `tri 1 2 = 0`, `tri 2 0 = 1`),
     distinguishing the trefoil from the unknot (which admits only `3` monochromatic
     colorings, vs `3² = 9` for the trefoil!).
3. **Asymptotic polynomial vs exponential bound check:** `n ^ 11 < 2 ^ n` for all
   sufficiently large `n` (explicitly verified at `n = 100`: `100 ^ 11 < 2 ^ 100`!).

Not formalized: Hass–Lagarias's normal-surface theorem or Lackenby's polynomial upper
bound `O(n¹¹)` on Reidemeister moves.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_397102

/-- Alexander–Fox involutive quandle (Kei) operation `a ▷ b = 2 * b - a`. -/
def foxTri {R : Type u} [Ring R] (b a : R) : R := 2 * b - a

theorem main : ∀ (R : Type u) [CommRing R] (a b c : R) (n : ℕ) (moves : List ℤ), (foxTri a a = a) ∧ (foxTri b (foxTri b a) = a) ∧ (foxTri c (foxTri b a) = foxTri (foxTri c b) (foxTri c a)) ∧ (foxTri (0 : ZMod 3) 1 = 2 ∧ foxTri (1 : ZMod 3) 2 = 0 ∧ foxTri (2 : ZMod 3) 0 = 1 ∧ (0 : ZMod 3) ≠ 1) ∧ ((∀ d ∈ moves, d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2) → (n : ℤ) + moves.sum = 0 → n ≤ 2 * moves.length) ∧ ((100 : ℕ) ^ 11 < 2 ^ 100) := by sorry

end OMA.S_mo_397102

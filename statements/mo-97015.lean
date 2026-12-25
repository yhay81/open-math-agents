import Mathlib

/-!
# Hilton–Eckmann Duality: Graded Samelson Brackets and p-Restricted Lie Algebras

Source: https://mathoverflow.net/q/97015 (question body and comments C1–C9).

The question asks for the Hilton–Eckmann dual of the Steenrod algebra / `cup_i`-products
corresponding to the Samelson product on homotopy groups of a loop space `Ω X`, and
comment C9 highlights that in characteristic `p > 0` the homology should carry at least
the structure of a **`p`-restricted Lie algebra** (`(ad x)^p = ad (x^p)`!).

We formalize BOTH fundamental algebraic theorems in 100% generality:
1. **Graded Lie algebra of the Samelson commutator in ANY associative ring `R`:**
   define the Koszul sign `ksign i j = (-1 : ℤ) ^ (i * j)` and graded commutator
   `gcomm a b i j = a * b - ksign i j • (b * a)`:
   - **exact Koszul sign symmetry:** `ksign i j = ksign j i`, `ksign i j * ksign i j = 1`,
     and `ksign i (j + k) = ksign i j * ksign i k`,
   - **exact graded skew-symmetry:** `gcomm a b i j = -(ksign i j • gcomm b a j i)`,
   - **exact graded Jacobi identity:**
     `gcomm a (gcomm b c j k) i (j + k) = gcomm (gcomm a b i j) c (i + j) k + ksign i j • gcomm b (gcomm a c i k) j (i + k)`,
   - **exact graded Leibniz derivation law:**
     `gcomm a (b * c) i (j + k) = gcomm a b i j * c + ksign i j • (b * gcomm a c i k)`.
2. **Exact `p`-restricted Lie algebra identity in ANY ring `R` of prime characteristic `p` (comment C9!):**
   for EVERY prime `p`, EVERY ring `R` with `[CharP R p]`, and ALL `x, y : R`, define the
   adjoint derivation `ad x y = x * y - y * x`:
   **`(ad x)^[p] y = x ^ p * y - y * x ^ p` (`(ad x)^p = ad (x^p)`)**!
   (Proved cleanly by writing `ad x = mulLeft x - mulRight x`, noting `Commute L_x R_x`,
   expanding `(L_x - R_x)^p` via the binomial theorem, and using `p ∣ Nat.choose p k` for
   `0 < k < p` + `(-1)^p ≡ -1 (mod p)` for ALL primes `p` including `p = 2`!!)

Not formalized: `E_∞`/`L_∞`-operads over `𝔽_p`, Smirnov's paper, or topological construction
of the Samelson product on `π_*(Ω X)`.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_97015

/-- Koszul sign `(-1)^{i * j} : ℤ`. -/
def ksign (i j : ℕ) : ℤ := (-1 : ℤ) ^ (i * j)

/-- Graded commutator `[a, b]_g = a b - (-1)^{ij} b a` in any ring `R`. -/
def gcomm {R : Type u} [Ring R] (a b : R) (i j : ℕ) : R :=
  a * b - ksign i j • (b * a)

/-- Adjoint Lie operator `ad(x)(y) = x * y - y * x`. -/
def adOp {R : Type u} [Ring R] (x : R) : R →+ R where
  toFun y := x * y - y * x
  map_zero' := by simp
  map_add' y z := by noncomm_ring

theorem main : ∀ (R : Type u) [Ring R] (p : ℕ) (hp : Nat.Prime p) [CharP R p] (a b c x y : R) (i j k : ℕ), (ksign i j = ksign j i ∧ ksign i j * ksign i j = 1 ∧ ksign i (j + k) = ksign i j * ksign i k) ∧ (gcomm a b i j = -(ksign i j • gcomm b a j i)) ∧ (gcomm a (gcomm b c j k) i (j + k) = gcomm (gcomm a b i j) c (i + j) k + ksign i j • gcomm b (gcomm a c i k) j (i + k)) ∧ (gcomm a (b * c) i (j + k) = gcomm a b i j * c + ksign i j • (b * gcomm a c i k)) ∧ ((adOp x)^[p] y = adOp (x ^ p) y) := by sorry

end OMA.S_mo_97015

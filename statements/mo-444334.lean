import Mathlib

/-!
# Lefschetz–Verdier Trace Formula, Permutation Fixed Points, and Diagram Compatibility

Source: https://mathoverflow.net/q/444334 (question body).

The question asks about compatibility of the Lefschetz–Verdier trace formula (SGA 5 III
Theorem 4.4) across categorical local Langlands via a commutative cube of derived
categories of étale and coherent sheaves.

We formalize the exact trace-theoretic core of the Lefschetz–Verdier formula and
compatibility with commuting squares / tensor products:
1. **Exact cyclicity and conjugation invariance of categorical trace (`Matrix.trace`):**
   for ANY commutative ring `R`, ANY `n, m : ℕ`, and matrices `A : Matrix (Fin n) (Fin m) R`,
   `B : Matrix (Fin m) (Fin n) R`:
   - **cyclicity:** **`(A * B).trace = (B * A).trace`** (functoriality of trace!),
   - **similarity / isomorphism invariance:** for any `M, P, Q : Matrix (Fin n) (Fin n) R`
     with `P * Q = 1` and `Q * P = 1`, **`(P * M * Q).trace = M.trace`**,
   - **commuting-square compatibility:** if a square commutes (`F * G = H * K`) with `G`
     invertible (`G * Ginv = 1` and `Ginv * G = 1`), then **`F.trace = (H * K * Ginv).trace`**,
     and if `F * P = P * F'` with `P` invertible, then **`F.trace = F'.trace`**!
2. **Exact Lefschetz fixed-point theorem for permutation representations:**
   for ANY finite set `Fin n` and ANY permutation `σ : Equiv.Perm (Fin n)`, define the
   permutation matrix `permMat R σ : Matrix (Fin n) (Fin n) R`:
   - **`(permMat R σ).trace = ((Finset.univ.filter fun i : Fin n => σ i = i).card : R)`**
     (trace of `σ^*` equals the exact number of fixed points of `σ`!),
   - **homomorphism property:** `permMat R (σ * τ) = permMat R σ * permMat R τ`!
3. **Exact Künneth multiplicativity of traces (Kronecker product):**
   for ANY `M : Matrix (Fin n) (Fin n) R` and `N : Matrix (Fin m) (Fin m) R`,
   **`(Matrix.kronecker M N).trace = M.trace * N.trace`**!

Not formalized: SGA 5 étale/coherent sheaves on `v`-stacks, `Bun_G` on the
Fargues–Fontaine curve, or the categorical local Langlands equivalence.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_444334

/-- Permutation matrix `M_{i, j} = δ_{i, σ(j)}` of `σ : Equiv.Perm (Fin n)`. -/
def permMat (R : Type u) [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if i = σ j then 1 else 0

theorem main : ∀ (R : Type u) [CommRing R] (n m : ℕ) (A : Matrix (Fin n) (Fin m) R) (B : Matrix (Fin m) (Fin n) R) (M P Q F G H K Ginv F' : Matrix (Fin n) (Fin n) R) (N : Matrix (Fin m) (Fin m) R) (σ τ : Equiv.Perm (Fin n)), ((A * B).trace = (B * A).trace) ∧ (P * Q = 1 → Q * P = 1 → (P * M * Q).trace = M.trace) ∧ (F * G = H * K → G * Ginv = 1 → Ginv * G = 1 → F.trace = (H * K * Ginv).trace) ∧ (F * P = P * F' → P * Q = 1 → Q * P = 1 → F.trace = F'.trace) ∧ ((permMat R σ).trace = ((Finset.univ.filter fun i : Fin n => σ i = i).card : R)) ∧ (permMat R (σ * τ) = permMat R σ * permMat R τ) ∧ ((Matrix.kronecker M N).trace = M.trace * N.trace) := by sorry

end OMA.S_mo_444334

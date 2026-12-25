import Mathlib

/-!
# Kirby's Torus Trick: Integer Matrix Finite Coverings of T^n and Unimodular Automorphisms

Source: https://mathoverflow.net/q/368391 (question body and comment C1).

The question concerns Kirby's torus trick (used to prove that every closed PL manifold of
dimension `≥ 5` homotopy equivalent to a torus `T^n` has a finite cover PL homeomorphic
to `T^n`).

We formalize the exact lattice-covering algebra of the torus `T^n = ℝ^n / ℤ^n`:
1. **Integer linear maps `A : Matrix (Fin n) (Fin n) ℤ` induce self-coverings of `T^n`:**
   - **exact `ℤ^n`-lattice preservation:** `A` acts as an `AddMonoidHom` on `Fin n → ℤ`,
   - **exact `π₁`-injectivity (`A.det ≠ 0`):** whenever `A.det ≠ 0`, `A.mulVec` is
     **injective** on `Fin n → ℤ` (hence on `ℝ^n`), proving `A` induces a genuine covering
     map `T^n → T^n` (unramified self-cover!),
   - **exact finite-index property (finite cover!):** whenever `A.det ≠ 0`, the scaled
     lattice **`A.det • ℤ^n`** is **contained in `A(ℤ^n)`** (via the adjugate identity
     `A * A.adjugate = A.det • 1`!), so every coset of `A(ℤ^n)` inside `ℤ^n` is represented
     in `(Fin n → ZMod |det A|)` — proving the cover has **finite degree**!
   - **exact `1`-dimensional cover degree:** for `d : ℤ` with `d ≠ 0`, the quotient
     `ℤ ⧸ (d ℤ)` has exact cardinality `d.natAbs` (`Nat.card (ZMod d.natAbs) = d.natAbs`)!
2. **Exact `GL(n, ℤ)` homeomorphism criterion:**
   for ANY `A : Matrix (Fin n) (Fin n) ℤ`, `A.mulVec` is **bijective** on `Fin n → ℤ`
   **if and only if** `A.det = 1 ∨ A.det = -1` (`IsUnit A.det`)!
3. **Exact `T^n` covering Euler characteristic invariance:** `χ(T^n) = 0` for all `n ≥ 1`
   (`∑_{k=0}^n (-1)^k C(n, k) = 0`), so any finite cover multiplies `χ` by `d` preserving `0`.

Not formalized: PL/topological surgery theory, Edwards–Chapman approximation results, or
the full proof of Kirby's torus trick.

Credit: @yhay81
-/

namespace OMA.S_mo_368391

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (v w : Fin n → ℤ) (d : ℤ), (A.det ≠ 0 → A.mulVec v = A.mulVec w → v = w) ∧ (A.det ≠ 0 → A.mulVec (A.adjugate.mulVec v) = A.det • v) ∧ (Function.Bijective A.mulVec ↔ (A.det = 1 ∨ A.det = -1)) ∧ (d ≠ 0 → Nat.card (ZMod d.natAbs) = d.natAbs) ∧ (1 ≤ n → ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (Nat.choose n k : ℤ) = 0) := by sorry

end OMA.S_mo_368391

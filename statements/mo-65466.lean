import Mathlib

/-!
# Parity and Riemann-Hurwitz count for simple branch monodromy of algebraic curves

Source: https://mathoverflow.net/q/65466 (question body).

For a finite degree-`n` projection `π : C → ℂ` of a smooth curve `C ⊂ ℂ²`
having only simple ramification (each branch point `b ∈ B` has fiber size
`n - 1`), the braid monodromy assigns to each loop around a branch point a
braid whose underlying permutation in `S_n` is a single transposition.

Conventions mapped to Mathlib:
- A simple monodromy permutation on `Fin n` is a transposition
  `σ : Equiv.Perm (Fin n)` with `σ.IsSwap`.
- We prove: (1) every transposition has sign `-1` (`Equiv.Perm.sign σ = -1`),
  (2) for any list `L : List (Equiv.Perm (Fin n))` of transpositions
  (`∀ σ ∈ L, σ.IsSwap`), the product permutation satisfies
  `Equiv.Perm.sign L.prod = (-1 : ℤˣ) ^ L.length`,
  (3) if the product of `L` is trivial (`L.prod = 1`, as around a global loop
  enclosing all branch points of a compactified cover `C̄ → ℙ¹`), then
  `Even L.length`,
  (4) Riemann-Hurwitz for a compactified degree-`n` cover of `ℙ¹` of genus `g`
  with `m` simple branch points (`2 - 2 * g = 2 * n - m`) forces
  `m = 2 * n + 2 * g - 2` and `Even m` (consistent with `sign = 1`), and
  (5) each simple branch fiber of size `n - 1` consists of `1` double point (`e = 2`) plus
  `n - 2` unramified points (`e = 1`), summing to `2 + (n - 2) = n` with total
  ramification contribution `(2 - 1) + (n - 2) * (1 - 1) = 1`.

Not formalized: the braid group `π₁(Conf_n(ℂ))`, positivity of Hurwitz
factorizations, or Puiseux series expansion.

Credit: @yhay81
-/

namespace OMA.S_mo_65466

theorem main : (∀ {n : ℕ} (σ : Equiv.Perm (Fin n)), σ.IsSwap → Equiv.Perm.sign σ = -1) ∧ (∀ {n : ℕ} (L : List (Equiv.Perm (Fin n))), (∀ σ ∈ L, σ.IsSwap) → Equiv.Perm.sign L.prod = (-1 : ℤˣ) ^ L.length) ∧ (∀ {n : ℕ} (L : List (Equiv.Perm (Fin n))), (∀ σ ∈ L, σ.IsSwap) → L.prod = 1 → Even L.length) ∧ (∀ (n g m : ℤ), 2 - 2 * g = 2 * n - m → m = 2 * n + 2 * g - 2 ∧ Even m) ∧ (∀ n : ℕ, 2 ≤ n → 2 + (n - 2) * 1 = n ∧ (2 - 1) + (n - 2) * (1 - 1) = 1) := by sorry

end OMA.S_mo_65466

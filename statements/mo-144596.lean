import Mathlib

/-!
# Pseudoisotopy Subgroup, Igusa Stability Range, and Time-Reversal Involution

Source: https://mathoverflow.net/q/144596 (question body and comments).

The question asks about homotopy groups of the space of smooth pseudoisotopies
`P(M)` of a closed manifold `M` beyond Cerf's theorem and Igusa's stability
theorem (1988).

We formalize the exact group-theoretic, duality, and stability-range arithmetic
components of pseudoisotopy theory:
1. Pseudoisotopy subgroup on `M × ℝ`: inside `Equiv.Perm (M × ℝ)` (modeling
   diffeomorphisms of `M × [0, 1]`), the subset of bijections fixing the
   bottom boundary `M × {0}` pointwise forms a `Subgroup`, and every element
   automatically preserves the complement `{ p | p.2 ≠ 0 }`.
2. Igusa's stability range `igusaRange n = min ((n - 7) / 2) ((n - 4) / 3)`
   (in `ℤ`, using Euclidean floor division):
   - Nonnegative iff `7 ≤ n`.
   - Exact low-dimensional values: `igusaRange 7 = 0`, `igusaRange 8 = 0`,
     `igusaRange 9 = 1`, `igusaRange 10 = 1`, `igusaRange 11 = 2`, `igusaRange 13 = 3`.
   - Exact crossover: `(n - 4) / 3 ≤ (n - 7) / 2 ↔ n = 9 ∨ 11 ≤ n`
     (with strict inequality for all `n ≥ 17`, and a tie at `n = 16`).
   - Unboundedness: for every `K : ℤ`, there exists `n : ℤ` with
     `K ≤ igusaRange n`.
3. Pseudoisotopy time-reversal involution `rev t = 1 - t` on `ℝ`:
   `rev (rev t) = t`, `rev 0 = 1`, `rev 1 = 0`, and `rev` maps `Set.Icc 0 1`
   onto itself.

Not stated: homotopy groups `π_k P(M)`, Cerf's theorem `π_0 P(M) = 0`, Igusa's
stability theorem for smooth concordances, and Weiss-Williams manifold
automorphism theory.

Credit: @yhay81
-/

namespace OMA.S_mo_144596

universe u

/-- Subgroup of `Equiv.Perm (M × ℝ)` fixing `M × {0}` pointwise. -/
def pseudoSubgroup (M : Type u) : Subgroup (Equiv.Perm (M × ℝ)) where
  carrier := { f | ∀ x : M, f (x, 0) = (x, 0) }
  mul_mem' := fun {f g} hf hg x => by
    change f (g (x, 0)) = (x, 0)
    rw [hg x, hf x]
  one_mem' := fun _ => rfl
  inv_mem' := fun {f} hf x => by
    apply f.injective
    have h := f.apply_symm_apply (x, 0)
    rw [hf x] at *
    simpa [Equiv.Perm.inv_def] using h

/-- Igusa stability bound `min(⌊(n - 7)/2⌋, ⌊(n - 4)/3⌋)` in `ℤ`. -/
def igusaRange (n : ℤ) : ℤ :=
  min ((n - 7) / 2) ((n - 4) / 3)

theorem main : (∀ (M : Type u) (f : Equiv.Perm (M × ℝ)), f ∈ pseudoSubgroup M → ∀ p : M × ℝ, p.2 ≠ 0 → (f p).2 ≠ 0) ∧ (∀ n : ℤ, (0 ≤ igusaRange n ↔ 7 ≤ n) ∧ ((n - 4) / 3 ≤ (n - 7) / 2 ↔ n = 9 ∨ 11 ≤ n)) ∧ (igusaRange 7 = 0 ∧ igusaRange 8 = 0 ∧ igusaRange 9 = 1 ∧ igusaRange 10 = 1 ∧ igusaRange 11 = 2 ∧ igusaRange 13 = 3) ∧ (∀ K : ℤ, ∃ n : ℤ, K ≤ igusaRange n) ∧ (∀ t : ℝ, (1 - (1 - t)) = t ∧ (1 : ℝ) - 0 = 1 ∧ (1 : ℝ) - 1 = 0 ∧ (t ∈ Set.Icc (0 : ℝ) 1 → 1 - t ∈ Set.Icc (0 : ℝ) 1)) := by sorry

end OMA.S_mo_144596

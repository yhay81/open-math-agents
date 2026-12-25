import Mathlib

/-!
# Igusa Tower Inverse Limit and Level-`p^n` Unit Cardinalities

Source: https://mathoverflow.net/questions/324444 (question body on the
Igusa tower as a projective limit along Frobenius, parametrizing elliptic curves
with compatible trivializations of anticanonical subgroups at every level `p^n`).

1. Level-`p^n` Galois/Igusa cover degree: for every prime `p` and `n ≥ 1`,
   `Fintype.card (ZMod (p ^ n))ˣ = p ^ (n - 1) * (p - 1)`.
2. Universal property of a projective limit `L = {s : ∀ n, X n // ∀ n, t n (s (n + 1)) = s n}`:
   for any object `Z` and compatible maps `f n : Z → X n` (`∀ n, t n ∘ f (n + 1) = f n`),
   there exists a unique map `u : Z → L` with `∀ n, (u z).1 n = f n z` (recovering
   a compatible trivialization sequence as a single point of the tower!).
3. Frobenius tower compatibility: if transition maps `t n : X (n + 1) → X n`
   are all surjective, then for every `n : ℕ` and `k : ℕ`, the iterated
   transition `X (n + k) → X n` is surjective, and the projection `L → X n`
   is surjective!

What is not formalized: integral models of modular/Shimura curves, Hasse
invariants, or canonical subgroups in Andreatta–Iovita–Pilloni.

Credit: @yhay81
-/

namespace OMA.S_mo_324444

theorem main : (∀ (p n : ℕ) [Fact p.Prime], 1 ≤ n → Fintype.card (ZMod (p ^ n))ˣ = p ^ (n - 1) * (p - 1)) ∧ (∀ (X : ℕ → Type) (t : ∀ n : ℕ, X (n + 1) → X n), let L := {s : ∀ n : ℕ, X n // ∀ n : ℕ, t n (s (n + 1)) = s n}; (∀ (Z : Type) (f : ∀ n : ℕ, Z → X n), (∀ n z, t n (f (n + 1) z) = f n z) → ∃! u : Z → L, ∀ n z, (u z).1 n = f n z) ∧ ((∀ n : ℕ, Function.Surjective (t n)) → ∀ (n : ℕ) (x : X n), ∃ s : L, s.1 n = x)) := by sorry

end OMA.S_mo_324444

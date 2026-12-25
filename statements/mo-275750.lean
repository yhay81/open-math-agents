import Mathlib

/-!
# Maximal Quasi-Unipotent Monodromy and Jordan Chain Dimension Bound

Source: https://mathoverflow.net/questions/275750 (question body on large
complex structure limits defined by `(T^s - id)^{n+1} = 0` and `(T^s - id)^n ≠ 0`
for the monodromy operator `T` on `H^n(X_s, ℤ)`).

1. Nilpotency stability under power refinement: if `T : Module.End K V` has
   `(T^s - 1)^{n+1} = 0`, then for every `k ≥ 1`, `(T^{ks} - 1)^{n+1} = 0`
   (factoring `T^{ks} - 1 = (T^s - 1) * ∑_{j < k} (T^s)^j`!).
2. Linear independence of maximal Jordan chain: if `N : Module.End K V` over a
   field `K` satisfies `N^{n+1} = 0` and `N^n ≠ 0`, then there exists `v : V`
   with `N^n v ≠ 0`, the vectors `j ↦ N^j v` (`j : Fin (n + 1)`) are linearly
   independent over `K`, and hence (for finite-dimensional `V`)
   `n + 1 ≤ Module.finrank K V`.
3. Finite-order obstruction: if `T^s = 1`, then `(T^s - 1)^n = 0` for all
   `n ≥ 1` (so finite-order monodromy is never maximally unipotent for `n ≥ 1`).

What is not formalized: uniqueness of central fibers of Calabi–Yau
degenerations or canonical relative Kähler–Einstein metrics.

Credit: @yhay81
-/

namespace OMA.S_mo_275750

theorem main : (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (T : Module.End K V) (s n k : ℕ), (T ^ s - 1) ^ (n + 1) = 0 → (T ^ (k * s) - 1) ^ (n + 1) = 0) ∧ (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (N : Module.End K V) (n : ℕ), N ^ (n + 1) = 0 → N ^ n ≠ 0 → ∃ v : V, LinearIndependent K (fun j : Fin (n + 1) ↦ (N ^ j.val) v) ∧ (FiniteDimensional K V → n + 1 ≤ Module.finrank K V)) ∧ (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (T : Module.End K V) (s n : ℕ), T ^ s = 1 → 1 ≤ n → (T ^ s - 1) ^ n = 0) := by sorry

end OMA.S_mo_275750

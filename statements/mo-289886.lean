import Mathlib

/-!
# Bloch's Algebraic Simplex `Δⁿ_k`: Face Maps and Cosimplicial Identities

Source: https://mathoverflow.net/questions/289886 (question body defining
Bloch's algebraic simplex `Δⁿ_k := Spec k[t₀, ..., t_n] / (t₀ + ... + t_n - 1)`
for higher Chow groups `CH^d(X, 2d - n)`).

1. Algebraic simplex carrier: over any commutative ring `R`, define
   `Δ n := {t : Fin (n + 1) → R | ∑ i, t i = 1}`.
2. Face maps `δ i : (Fin (n + 1) → R) → (Fin (n + 2) → R)` given by
   `Fin.insertNth (α := fun _ ↦ R) i 0` (setting `t_i = 0`):
   - `δ i` preserves the hyperplane `∑ t_k = 1` (maps `Δ n → Δ (n + 1)`!).
   - `δ i` is injective and hits precisely `{t ∈ Δ (n + 1) | t i = 0}`.
3. Cosimplicial face identity: for `i : Fin (n + 2)` and `j : Fin (n + 1)` with
   `i.val ≤ j.val`, `δ j.succ (δ i t) = δ i.castSucc (δ j t)` (Wait: verify
   `Fin.insertNth (α := fun _ ↦ R) i.castSucc 0 (Fin.insertNth (α := fun _ ↦ R) j 0 t) = Fin.insertNth (α := fun _ ↦ R) j.succ 0 (Fin.insertNth (α := fun _ ↦ R) i 0 t)`!).
4. Non-degeneracy: `Δ n` is nonempty (`Fin.single 0 1 ∈ Δ n`).

What is not formalized: Bloch's higher Chow complex `z^d(X, 2d - *)`, étale
hypercohomology, or the cycle class map to Deligne cohomology.

Credit: @yhay81
-/

namespace OMA.S_mo_289886

theorem main : ∀ (R : Type) [CommRing R] (n : ℕ), (∃ t : Fin (n + 1) → R, ∑ k, t k = 1) ∧ (∀ (i : Fin (n + 2)) (t : Fin (n + 1) → R), (∑ k, Fin.insertNth (α := fun _ ↦ R) i (0 : R) t k) = ∑ k, t k) ∧ (∀ (i : Fin (n + 2)) (s : Fin (n + 2) → R), (∃ t : Fin (n + 1) → R, Fin.insertNth (α := fun _ ↦ R) i (0 : R) t = s ∧ ∑ k, t k = ∑ k, s k) ↔ s i = 0) ∧ (∀ (i : Fin (n + 2)) (j : Fin (n + 2)) (t : Fin (n + 1) → R), i.val ≤ j.val → Fin.insertNth (α := fun _ ↦ R) j.succ (0 : R) (Fin.insertNth (α := fun _ ↦ R) i (0 : R) t) = Fin.insertNth (α := fun _ ↦ R) i.castSucc (0 : R) (Fin.insertNth (α := fun _ ↦ R) j (0 : R) t)) := by sorry

end OMA.S_mo_289886

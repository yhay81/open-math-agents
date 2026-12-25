import Mathlib

/-!
# Schur Functors, Semistandard Young Tableaux, and sl_2 Highest-Weight Basis

Source: https://mathoverflow.net/q/37684
The question states two facts:
1. Restricting the irreducible polynomial representations of Vec (Schur functors indexed by
   partitions λ) to End(C^n), the partitions with more than n rows restrict to 0, while the
   partitions with at most n rows remain nonzero and index the irreducible representations.
2. For Lusztig's canonical basis B of U(n_-), on any irreducible representation V with highest
   weight vector v, the nonzero elements b • v form a basis of V.

This formalization states:
1. Exterior power vanishing: for any nontrivial commutative ring R and free module Fin n → R,
   ExteriorPower.exteriorPower k (Fin n → R) is trivial (Subsingleton) iff k > n.
2. Semistandard Young tableaux (whose count is the dimension of the Schur module S^λ(C^n) and
   the number of monomials in the Schur polynomial s_λ(x_1, ..., x_n)): for a partition λ (list of
   positive integers in weakly decreasing order), Nonempty (SSYT λ n) ↔ λ.length ≤ n.
   Moreover, for a single row [k] (with n ≥ 1) the cardinality is Nat.choose (n + k - 1) k, and
   for a single column of length k the cardinality is Nat.choose n k.
3. For sl_2 over any field k of characteristic 0 and any m : ℕ, the explicit (m+1)-dimensional
   representation V_m = Fin (m + 1) → k with operators E, F, H satisfies the sl_2 bracket
   relations [E, F] = H, [H, E] = 2E, [H, F] = -2F, the highest-weight vector v_0 = e_0 satisfies
   E v_0 = 0 and H v_0 = m v_0, F^j v_0 ≠ 0 ↔ j ≤ m, the vectors {F^j v_0 | j ≤ m} form a basis
   of V_m, and V_m is irreducible (every nonzero submodule stable under E, F, H equals ⊤).

Not formalized: the full Schur-Weyl classification of all polynomial irreps of End(C^n) or
higher-rank Lusztig canonical bases of U(n_-).

Credit: @yhay81
-/

namespace OMA.S_mo_37684

/-- A partition represented as a weakly decreasing list of positive natural numbers. -/
def IsPartition (lam : List ℕ) : Prop :=
  (∀ x ∈ lam, 0 < x) ∧ lam.Pairwise (· ≥ ·)

/-- A semistandard Young tableau of shape `lam` with entries in `Fin n`:
weakly increasing along rows, strictly increasing down columns. -/
structure SSYT (lam : List ℕ) (n : ℕ) where
  entry : ∀ (r : Fin lam.length), Fin (lam.get r) → Fin n
  row_mono : ∀ (r : Fin lam.length) (c1 c2 : Fin (lam.get r)), c1 ≤ c2 → entry r c1 ≤ entry r c2
  col_strict : ∀ (r1 r2 : Fin lam.length) (c1 : Fin (lam.get r1)) (c2 : Fin (lam.get r2)),
    r1 < r2 → c1.val = c2.val → entry r1 c1 < entry r2 c2

/-- Standard basis vector `e_j` in `Fin (m + 1) → k`. -/
def stdVec (k : Type) [Field k] (m : ℕ) (j : Fin (m + 1)) : Fin (m + 1) → k :=
  fun i => if i = j then 1 else 0

/-- The `sl_2` lowering operator `F` on `V_m`: `F(e_j) = e_{j+1}` for `j < m`, `F(e_m) = 0`. -/
def sl2F (k : Type) [Field k] (m : ℕ) : (Fin (m + 1) → k) →ₗ[k] (Fin (m + 1) → k) where
  toFun v i := if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0
  map_add' u v := by
    funext i; simp only [Pi.add_apply]
    by_cases h : 0 < i.val
    · rw [dif_pos h, dif_pos h, dif_pos h]
    · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
  map_smul' r v := by
    funext i; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    by_cases h : 0 < i.val
    · rw [dif_pos h, dif_pos h]
    · rw [dif_neg h, dif_neg h, mul_zero]

/-- The `sl_2` raising operator `E` on `V_m`: `E(e_j) = j(m - j + 1) e_{j-1}`. -/
def sl2E (k : Type) [Field k] (m : ℕ) : (Fin (m + 1) → k) →ₗ[k] (Fin (m + 1) → k) where
  toFun v i :=
    if h : i.val < m then
      (((i.val + 1) * (m - i.val) : ℕ) : k) * v ⟨i.val + 1, by omega⟩
    else 0
  map_add' u v := by
    funext i; by_cases h : i.val < m <;> simp [h, mul_add]
  map_smul' r v := by
    funext i; by_cases h : i.val < m <;> simp [h]; ring

/-- The `sl_2` Cartan operator `H` on `V_m`: `H(e_j) = (m - 2j) e_j`. -/
def sl2H (k : Type) [Field k] (m : ℕ) : (Fin (m + 1) → k) →ₗ[k] (Fin (m + 1) → k) where
  toFun v i := ((m : k) - 2 * (i.val : k)) * v i
  map_add' u v := by funext i; simp only [Pi.add_apply, mul_add]
  map_smul' r v := by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem main : ∀ (R : Type) [CommRing R] [Nontrivial R] (n : ℕ), (∀ k : ℕ, Subsingleton (⋀[R]^k (Fin n → R)) ↔ n < k) ∧ (∀ lam : List ℕ, IsPartition lam → (Nonempty (SSYT lam n) ↔ lam.length ≤ n)) ∧ (∀ k : ℕ, 0 < n → Nat.card (SSYT [k] n) = Nat.choose (n + k - 1) k) ∧ (∀ k : ℕ, Nat.card (SSYT (List.replicate k 1) n) = Nat.choose n k) ∧ (∀ (k : Type) [Field k] [CharZero k] (m : ℕ), let E := sl2E k m; let F := sl2F k m; let H := sl2H k m; let v0 := stdVec k m 0; E.comp F - F.comp E = H ∧ H.comp E - E.comp H = (2 : k) • E ∧ H.comp F - F.comp H = (-2 : k) • F ∧ E v0 = 0 ∧ H v0 = (m : k) • v0 ∧ (∀ j : ℕ, (F ^ j) v0 ≠ 0 ↔ j ≤ m) ∧ (∀ c : Fin (m + 1) → k, (∑ j : Fin (m + 1), c j • (F ^ j.val) v0 = 0) → c = 0) ∧ (∀ v : Fin (m + 1) → k, ∃ c : Fin (m + 1) → k, v = ∑ j : Fin (m + 1), c j • (F ^ j.val) v0) ∧ (∀ W : Submodule k (Fin (m + 1) → k), W ≠ ⊥ → (∀ w ∈ W, E w ∈ W) → (∀ w ∈ W, F w ∈ W) → (∀ w ∈ W, H w ∈ W) → W = ⊤)) := by sorry

end OMA.S_mo_37684

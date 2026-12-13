import OMAStatements.S_mo_355946
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

open OMA.S_mo_355946

theorem OMA.solution : type_of% @OMA.S_mo_355946.main := by
  intro E S _ _ n hn f hhull hperm haff fTilde
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hmean_mem : ∀ x : Fin n → E, arithMean x ∈ convexHull ℝ (Set.range x) := by
    intro x
    have hsum : arithMean x = ∑ i : Fin n, (n : ℝ)⁻¹ • x i := by
      rw [arithMean, Finset.smul_sum]
    rw [hsum]
    refine (convex_convexHull ℝ (Set.range x)).sum_mem ?_ ?_ ?_
    · intro i _
      exact inv_nonneg.mpr hn_pos.le
    · simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn_ne]
    · intro i _
      exact subset_convexHull ℝ (Set.range x) ⟨i, rfl⟩
  have hmean_perm : ∀ (x : Fin n → E) (σ : Equiv.Perm (Fin n)), arithMean (x ∘ σ) = arithMean x := by
    intro x σ
    unfold arithMean
    congr 1
    exact Equiv.sum_comp σ x
  have hT_eq : ∀ (T : E →ᵃ[ℝ] E) (v : E), T v = T.linear v + T 0 := by
    intro T v
    have h := T.map_vadd 0 v
    simpa [vadd_eq_add] using h
  have hmean_aff : ∀ (x : Fin n → E) (T : E →ᵃ[ℝ] E), arithMean (T ∘ x) = T (arithMean x) := by
    intro x T
    rw [hT_eq T (arithMean x)]
    unfold arithMean
    have hsum_eq : ∑ i : Fin n, (T ∘ x) i = ∑ i : Fin n, (T.linear (x i) + T 0) :=
      Finset.sum_congr rfl fun i _ => hT_eq T (x i)
    rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_add, map_smul, map_sum]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ n (T 0), smul_smul, inv_mul_cancel₀ hn_ne, one_smul]
  refine ⟨?_, ?_, ?_⟩
  · intro x s
    exact (convex_convexHull ℝ (Set.range x)) (hhull x s) (hmean_mem x)
      (by norm_num) (by norm_num) (by norm_num)
  · intro x σ s
    simp only [fTilde, hperm x σ s, hmean_perm x σ]
  · intro x T s
    simp only [fTilde, haff x T s, hmean_aff x T]
    rw [hT_eq T (f x s), hT_eq T (arithMean x),
      hT_eq T ((1 / 2 : ℝ) • f x s + (1 / 2 : ℝ) • arithMean x)]
    simp only [map_add, map_smul, smul_add]
    have hhalf : (1 / 2 : ℝ) • T 0 + (1 / 2 : ℝ) • T 0 = T 0 := by
      rw [← add_smul]
      norm_num
    rw [add_add_add_comm, hhalf]

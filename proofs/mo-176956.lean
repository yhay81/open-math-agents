import OMAStatements.S_mo_176956
import Mathlib

open OMA.S_mo_176956

theorem OMA.solution : type_of% @OMA.S_mo_176956.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Partial derivative of diagQuad
    intro n s y i _
    have hsplit : (fun t : ℝ => diagQuad s (Function.update y i t)) =
        (fun t : ℝ => s i * t ^ 2 + ∑ j ∈ Finset.univ.erase i, s j * y j ^ 2) := by
      ext t
      unfold diagQuad
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hsplit]
    have hd : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y i) (y i) := by
      simpa using hasDerivAt_pow 2 (y i)
    have hmul : HasDerivAt (fun t : ℝ => s i * t ^ 2) (s i * (2 * y i)) (y i) :=
      hd.const_mul (s i)
    have hadd := hmul.add_const (∑ j ∈ Finset.univ.erase i, s j * y j ^ 2)
    simpa [mul_assoc, mul_left_comm] using hadd
  · -- (2) Critical-point bijection
    intro n s y hs
    constructor
    · intro h; ext i
      have h2s : (2 : ℝ) * s i ≠ 0 := mul_ne_zero (by norm_num) (hs i)
      exact (mul_eq_zero.mp (h i)).resolve_left h2s
    · intro h i; simp [h]
  · -- (3) Block-diagonal Hessian determinant factorization
    intro m n H s
    have hdet : (Matrix.fromBlocks H 0 0 (Matrix.diagonal (fun i : Fin n => 2 * s i))).det =
        H.det * ∏ i : Fin n, (2 * s i) := by
      rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal]
    refine ⟨hdet, fun hs => ?_⟩
    rw [hdet]
    have hprod_ne : (∏ i : Fin n, (2 * s i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (by norm_num) (hs i)
    constructor
    · intro h; exact (mul_ne_zero_iff.mp h).1
    · intro h; exact mul_ne_zero h hprod_ne
  · -- (4) Additivity of negative index under direct sum
    intro n₁ n₂ s₁ s₂
    classical
    unfold negIndex
    have heq : (Finset.univ.filter (fun i : Fin (n₁ + n₂) => (Sum.elim s₁ s₂ ∘ finSumFinEquiv.symm) i < 0)).card =
        (Finset.univ.filter (fun i : Fin n₁ => s₁ i < 0)).card +
        (Finset.univ.filter (fun j : Fin n₂ => s₂ j < 0)).card := by
      rw [Finset.card_filter]
      rw [← Fintype.sum_equiv finSumFinEquiv
            (fun x : Fin n₁ ⊕ Fin n₂ => if Sum.elim s₁ s₂ x < 0 then 1 else 0)
            (fun i : Fin (n₁ + n₂) => if (Sum.elim s₁ s₂ ∘ finSumFinEquiv.symm) i < 0 then 1 else 0)
            (fun x => by simp)]
      rw [Fintype.sum_sum_type]
      simp only [Finset.card_filter, Sum.elim_inl, Sum.elim_inr]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
    exact heq
  · -- (5) Morse Euler characteristic shift by (-1)^k
    intro k r c
    constructor
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_add]; ring
    · intro hk
      rw [Finset.sum_congr rfl fun i _ => by rw [pow_add, hk.neg_one_pow, mul_one]]

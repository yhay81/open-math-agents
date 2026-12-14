import OMAStatements.S_mo_481486
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

open OMA.S_mo_481486

private lemma continuous_mat_mul_right {n p : ℕ} (B : Matrix (Fin p) (Fin p) ℝ) :
    Continuous (fun X : Matrix (Fin n) (Fin p) ℝ => X * B) :=
  continuous_id.matrix_mul continuous_const

private lemma continuous_transpose_mul {n p : ℕ} :
    Continuous (fun X : Matrix (Fin n) (Fin p) ℝ => X.transpose * X) :=
  continuous_id.matrix_transpose.matrix_mul continuous_id

theorem OMA.solution : type_of% @OMA.S_mo_481486.main := by
  intro n p C
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    rw [Finset.sum_comm, ← hX]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  · let K : Set (Matrix (Fin n) (Fin p) ℝ) :=
      Set.univ.pi fun _ => Set.univ.pi fun j => Set.Icc (-(|C j j| + 1)) (|C j j| + 1)
    have hK_compact : IsCompact K :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have hclosed : IsClosed (stiefelC n p C) :=
      isClosed_singleton.preimage (continuous_transpose_mul (n := n) (p := p))
    refine hK_compact.of_isClosed_subset hclosed ?_
    intro X hX i _ j _
    have hdiag : ∑ k : Fin n, (X k j) ^ 2 = C j j := by
      have h := congrFun (congrFun hX j) j
      simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using h
    have hsq : (X i j) ^ 2 ≤ C j j := by
      rw [← hdiag]
      exact Finset.single_le_sum (fun k _ => sq_nonneg (X k j)) (Finset.mem_univ i)
    have habs : (X i j) ^ 2 ≤ |C j j| := hsq.trans (le_abs_self _)
    have hM : 0 ≤ |C j j| := abs_nonneg _
    have hbound : |X i j| ≤ |C j j| + 1 := by
      by_contra hlt
      push Not at hlt
      have : (|C j j| + 1) ^ 2 < |X i j| ^ 2 := by nlinarith
      rw [sq_abs] at this
      nlinarith
    exact abs_le.mp hbound
  · intro B Binv hBB hBinvB hC
    have hto : ∀ X : stiefelC n p 1, X.1 * B ∈ stiefelC n p C := fun X => by
      show (X.1 * B).transpose * (X.1 * B) = C
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc X.1.transpose,
        X.2, Matrix.one_mul, hC]
    have hinv : ∀ Y : stiefelC n p C, Y.1 * Binv ∈ stiefelC n p 1 := fun Y => by
      show (Y.1 * Binv).transpose * (Y.1 * Binv) = 1
      calc (Y.1 * Binv).transpose * (Y.1 * Binv)
          = Binv.transpose * (Y.1.transpose * Y.1) * Binv := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = Binv.transpose * (B.transpose * B) * Binv := by rw [Y.2, hC]
        _ = (Binv.transpose * B.transpose) * (B * Binv) := by simp only [Matrix.mul_assoc]
        _ = (B * Binv).transpose * (B * Binv) := by rw [Matrix.transpose_mul]
        _ = 1 := by rw [hBB, Matrix.transpose_one, Matrix.one_mul]
    refine ⟨{
      toFun := fun X => ⟨X.1 * B, hto X⟩
      invFun := fun Y => ⟨Y.1 * Binv, hinv Y⟩
      left_inv := fun X => Subtype.ext (by simp [Matrix.mul_assoc, hBB])
      right_inv := fun Y => Subtype.ext (by simp [Matrix.mul_assoc, hBinvB])
      continuous_toFun := ((continuous_mat_mul_right B).comp continuous_subtype_val).subtype_mk hto
      continuous_invFun := ((continuous_mat_mul_right Binv).comp continuous_subtype_val).subtype_mk hinv
    }⟩

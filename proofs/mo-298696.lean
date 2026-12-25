import OMAStatements.S_mo_298696
import Mathlib

namespace OMA.P_mo_298696

open OMA.S_mo_298696

end OMA.P_mo_298696

open OMA.P_mo_298696 OMA.S_mo_298696 in
theorem OMA.solution : type_of% @OMA.S_mo_298696.main := by
  intro n m h k L E s
  have hdual : handleEuler (dualHandles h) = (-1 : ℤ) ^ n * handleEuler h := by
    unfold handleEuler dualHandles
    let rev : Fin (n + 1) ≃ Fin (n + 1) :=
      { toFun := fun i => ⟨n - i.val, by omega⟩
        invFun := fun i => ⟨n - i.val, by omega⟩
        left_inv := fun i => Fin.ext (by dsimp only; omega)
        right_inv := fun i => Fin.ext (by dsimp only; omega) }
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv rev _ _ fun i => ?_).symm
    have hsign : (-1 : ℤ) ^ i.val = (-1 : ℤ) ^ n * (-1 : ℤ) ^ (n - i.val) := by
      rw [← pow_add, show n + (n - i.val) = i.val + 2 * (n - i.val) by omega,
        pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, mul_one]
    have hrev : h ⟨n - (rev i).val, by dsimp only [rev]; omega⟩ = h i :=
      congr_arg h (Fin.ext (by dsimp only [rev]; exact Nat.sub_sub_self (Nat.lt_succ_iff.mp i.isLt)))
    dsimp only [rev] at hrev ⊢
    rw [hrev, hsign, ← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  refine ⟨?_, hdual, ?_, ?_, ?_, ?_, ⟨by decide, by decide⟩⟩
  · unfold handleEuler addCancelPair
    simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [Fin.val_castSucc, Fin.val_succ, pow_succ]
    ring
  · intro hodd hsym
    rw [hsym, hodd.neg_one_pow] at hdual
    linarith
  · intro hsym
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hsym, Matrix.mul_assoc]
  · intro hu
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hsq : E.det * E.det = 1 := by
      rcases Int.isUnit_iff.mp hu with h1 | h1 <;> simp [h1]
    calc E.det * L.det * E.det = (E.det * E.det) * L.det := by ring
      _ = L.det := by rw [hsq, one_mul]
  · intro hs
    have hdet : (kirbyBlowup L s).det = L.det * s := by
      rw [← Matrix.det_transpose, Matrix.det_succ_row (kirbyBlowup L s).transpose (Fin.last m)]
      have hsum : ∀ j : Fin (m + 1), j ≠ Fin.last m →
          (kirbyBlowup L s).transpose (Fin.last m) j = 0 := fun j hj => by
        obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
        simp [Matrix.transpose_apply, kirbyBlowup, Fin.lastCases_last, Fin.lastCases_castSucc]
      rw [Finset.sum_eq_single (Fin.last m)]
      · have hdiag : (kirbyBlowup L s).transpose (Fin.last m) (Fin.last m) = s := by
          simp [Matrix.transpose_apply, kirbyBlowup, Fin.lastCases_last]
        have hsub : (kirbyBlowup L s).transpose.submatrix (Fin.last m).succAbove (Fin.last m).succAbove =
            L.transpose := by
          ext i j
          simp [Matrix.submatrix_apply, Matrix.transpose_apply, Fin.succAbove_last,
            kirbyBlowup, Fin.lastCases_castSucc]
        rw [hdiag, hsub, Matrix.det_transpose]
        have hsg : (-1 : ℤ) ^ ((Fin.last m).val + (Fin.last m).val) = 1 := by
          simp [Fin.val_last, ← two_mul, pow_mul]
        rw [hsg, one_mul, mul_comm]
      · intro j _ hj; rw [hsum j hj, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have htr : (kirbyBlowup L s).trace = L.trace + s := by
      simp only [Matrix.trace, Matrix.diag]
      rw [Fin.sum_univ_castSucc]
      simp only [kirbyBlowup, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
    refine ⟨?_, htr⟩
    rw [hdet, abs_mul]
    rcases hs with rfl | rfl <;> simp

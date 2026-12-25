import OMAStatements.S_mo_478930
import Mathlib

namespace OMA.P_mo_478930

open OMA.S_mo_478930

lemma conj_pow {R : Type u} [CommRing R] {n : ℕ}
    (P A Q : Matrix (Fin n) (Fin n) R) (hQP : Q * P = 1) (k : ℕ) :
    (P * A * Q) ^ k = P * A ^ k * Q ∨ k = 0 := by
  induction k with
  | zero => exact Or.inr rfl
  | succ k ih =>
    left
    cases k with
    | zero => simp
    | succ k' =>
      rcases ih with ih | h0
      · rw [pow_succ, ih, pow_succ]
        calc P * A ^ (k' + 1) * Q * (P * A * Q)
            = P * A ^ (k' + 1) * (Q * P) * A * Q := by simp only [Matrix.mul_assoc]
          _ = P * A ^ (k' + 1) * 1 * A * Q := by rw [hQP]
          _ = P * (A ^ (k' + 1) * A) * Q := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      · omega

end OMA.P_mo_478930

open OMA.P_mo_478930 OMA.S_mo_478930 in
theorem OMA.solution : type_of% @OMA.S_mo_478930.main := by
  intro R _ n k A P Q B g u w v₁ v₂ v₃ v₄
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro hPQ hQP
    refine ⟨?_, ?_⟩
    · rcases conj_pow P A Q hQP k with hk | rfl
      · rw [hk, Matrix.trace_mul_comm (P * A ^ k) Q, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
      · simp
    · rw [Matrix.det_mul, Matrix.det_mul]
      have hdet : P.det * Q.det = 1 := by rw [← Matrix.det_mul, hPQ, Matrix.det_one]
      calc P.det * A.det * Q.det = (P.det * Q.det) * A.det := by ring
        _ = A.det := by rw [hdet, one_mul]
  · rw [pow_two, Matrix.trace, Matrix.trace, Fin.sum_univ_two, Fin.sum_univ_two, Matrix.det_fin_two]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, pow_two, Matrix.add_apply, Matrix.sub_apply,
        Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Matrix.zero_apply, Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply,
        Matrix.det_fin_two, ite_true, ite_false,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide] <;> ring
  · intro hdet
    unfold sl2Brk
    rw [Matrix.det_fin_two] at hdet
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (u 0 * w 1 - u 1 * w 0) * hdet
  · unfold sl2Brk; ring

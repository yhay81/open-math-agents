import OMAStatements.S_mo_444334
import Mathlib

namespace OMA.P_mo_444334

open OMA.S_mo_444334

end OMA.P_mo_444334

open OMA.P_mo_444334 OMA.S_mo_444334 in
theorem OMA.solution : type_of% @OMA.S_mo_444334.main := by
  intro R _ n m A B M P Q F G H K Ginv F' N σ τ
  refine ⟨Matrix.trace_mul_comm A B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hPQ hQP
    rw [Matrix.trace_mul_comm (P * M) Q, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
  · intro hcomm hGG hGG'
    have hF : F = H * K * Ginv := by
      calc F = F * 1 := (Matrix.mul_one F).symm
        _ = F * (G * Ginv) := by rw [hGG]
        _ = (F * G) * Ginv := (Matrix.mul_assoc F G Ginv).symm
        _ = H * K * Ginv := by rw [hcomm]
    rw [hF]
  · intro hcomm hPQ hQP
    have hF : F = P * F' * Q := by
      calc F = F * 1 := (Matrix.mul_one F).symm
        _ = F * (P * Q) := by rw [hPQ]
        _ = (F * P) * Q := (Matrix.mul_assoc F P Q).symm
        _ = P * F' * Q := by rw [hcomm]
    rw [hF, Matrix.trace_mul_comm (P * F') Q, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
  · simp only [Matrix.trace, Matrix.diag_apply, permMat, Matrix.of_apply]
    rw [Finset.sum_boole]
    have hfilt : Finset.univ.filter (fun i : Fin n => i = σ i) =
        Finset.univ.filter (fun i : Fin n => σ i = i) := by
      ext i; simp [eq_comm]
    rw [hfilt]
  · ext i j
    simp only [permMat, Matrix.of_apply, Matrix.mul_apply, Equiv.Perm.mul_apply]
    rw [Finset.sum_eq_single (τ j)]
    · by_cases h : i = σ (τ j) <;> simp [h]
    · intro k _ hk
      simp [hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.kronecker, Matrix.kroneckerMap_apply]
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

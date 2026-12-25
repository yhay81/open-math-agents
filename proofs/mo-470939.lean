import OMAStatements.S_mo_470939
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_470939.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro S a ha
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun i ↦ Real.sqrt (a i)) (fun i ↦ Real.sqrt (a i) * a i)
    have h1 : ∑ i ∈ S, Real.sqrt (a i) * (Real.sqrt (a i) * a i) = ∑ i ∈ S, a i ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (ha i hi), sq]
    have h2 : ∑ i ∈ S, Real.sqrt (a i) ^ 2 = ∑ i ∈ S, a i := by
      refine Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (ha i hi)
    have h3 : ∑ i ∈ S, (Real.sqrt (a i) * a i) ^ 2 = ∑ i ∈ S, a i ^ 3 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [mul_pow, Real.sq_sqrt (ha i hi)]; ring
    rwa [h1, h2, h3] at hcs
  · intro y hy
    rw [← Real.rpow_add hy]
    congr 1; norm_num
  · intro y hy
    exact ⟨Real.rpow_lt_rpow_of_exponent_lt hy (by norm_num),
      Real.rpow_lt_rpow_of_exponent_lt hy (by norm_num)⟩

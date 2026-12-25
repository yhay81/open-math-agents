import OMAStatements.S_mo_80275
import Mathlib

open OMA.S_mo_80275

theorem OMA.solution : type_of% @OMA.S_mo_80275.main := by
  intro R _ v
  have hv : (v : R) * ((v⁻¹ : Rˣ) : R) = 1 := Units.mul_inv v
  have hv' : ((v⁻¹ : Rˣ) : R) * (v : R) = 1 := Units.inv_mul v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; funext i; fin_cases i <;>
      simp [mulTs, qParam] <;> ring
  · intro x; funext i; fin_cases i <;>
      simp [mulTt, qParam] <;> ring
  · intro x; funext i; fin_cases i <;>
      simp [mulTs, mulTt, qParam] <;> ring
  · funext i; fin_cases i <;>
      simp [mulCs, Cs, mulTs, e1, qParam] <;>
      ring_nf <;>
      simp [pow_two, hv'] <;>
      ring
  · funext i; fin_cases i <;>
      simp [mulCt, Ct, mulTt, e1, qParam] <;>
      ring_nf <;>
      simp [pow_two, hv'] <;>
      ring
  · funext i; fin_cases i <;>
      simp [mulCs, Cts, mulCt, Cs, mulTs, mulTt, Csts, e1, qParam] <;>
      ring_nf <;>
      simp [pow_two, hv'] <;>
      ring
  · funext i; fin_cases i <;>
      simp [mulCt, Cst, mulCs, Ct, mulTs, mulTt, Csts, e1, qParam] <;>
      ring_nf <;>
      simp [pow_two, hv'] <;>
      ring
  · funext i; fin_cases i <;>
      simp [mulCs, Csts, mulTs, qParam] <;>
      ring_nf <;>
      (try simp [pow_two, hv']) <;>
      (try (rw [show ((v⁻¹ : Rˣ) : R) ^ 3 * (v : R) = ((v⁻¹ : Rˣ) : R) ^ 2 * (((v⁻¹ : Rˣ) : R) * (v : R)) by ring, hv', mul_one])) <;>
      ring
  · intro hnt heq
    have h1 := congrFun heq 1
    simp [mulCs, Cts, mulCt, Cs, mulTs, mulTt, Csts, e1, qParam] at h1
    have h10 : (1 : R) = 0 := by
      have : (v : R) * ((v⁻¹ : Rˣ) : R) = 1 := hv
      linear_combination h1 - this
    exact one_ne_zero h10

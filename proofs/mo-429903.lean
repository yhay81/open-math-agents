import OMAStatements.S_mo_429903
import Mathlib

open OMA.S_mo_429903

theorem OMA.solution : type_of% @OMA.S_mo_429903.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _ _ a b
    refine ⟨?_, mul_pow a b 2⟩
    have h2 : (2 : A) = 0 := CharP.cast_eq_zero A 2
    calc (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
      _ = a ^ 2 + b ^ 2 := by rw [h2, zero_mul, add_zero]
  · intro A _ sq hcart a b
    refine ⟨?_, ?_⟩
    · simpa using hcart 0 a b
    · have h := hcart 1 a b
      rw [Finset.sum_range_succ, Finset.sum_range_one] at h
      simpa using h
  · intro A B sqA sqB _ _ e he0 hcomm
    constructor
    · intro hA b
      have h := hcomm (e.symm b)
      rw [Equiv.apply_symm_apply, hA, he0] at h
      exact h.symm
    · intro hB a
      apply e.injective
      rw [hcomm, hB, he0]
  · refine ⟨?_, ?_, ?_⟩
    · intro a b
      funext i
      fin_cases i
      · simp [rp2Sq1, rp2Mul]
      · simp [rp2Sq1, rp2Mul]
      · simp [rp2Sq1, rp2Mul]; ring
    · refine ⟨![0, 1, 0], fun h => ?_⟩
      have h2 := congrFun h 2
      simp [rp2Sq1] at h2
    · rintro ⟨e, he0, he⟩
      have h1 : rp2Sq1 ![0, 1, 0] = 0 := by
        apply e.injective
        rw [he, he0]
      have h2 := congrFun h1 2
      simp [rp2Sq1] at h2

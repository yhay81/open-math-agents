import OMAStatements.S_mo_421717
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_421717.main := by
  intro a b ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · constructor
    · intro hirr
      exfalso
      have hfac : (X ^ 2 + C (0 : ℚ) * X + C 0 : ℚ[X]) = X * X := by simp [sq]
      rw [hfac] at hirr
      have hu := hirr.isUnit_or_isUnit rfl
      have hd : (X : ℚ[X]).natDegree = 1 := natDegree_X
      rcases hu with h | h <;> have := natDegree_eq_zero_of_isUnit h <;> omega
    · intro h; norm_num at h
  · refine ⟨fun _ => rfl, fun _ => ?_⟩
    have hdeg : (X ^ 2 + C (0 : ℚ) * X + C 1 : ℚ[X]).natDegree = 2 := by
      simp only [map_zero, zero_mul, add_zero, map_one]; compute_degree!
    refine (irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr ?_
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    have hval := (mem_roots (by
      intro h0
      have := congrArg natDegree h0
      rw [hdeg, natDegree_zero] at this
      norm_num at this)).mp hr
    simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_mul, eval_C] at hval
    nlinarith
  · constructor
    · intro hirr
      exfalso
      have hfac : (X ^ 2 + C (1 : ℚ) * X + C 0 : ℚ[X]) = X * (X + 1) := by
        simp; ring
      rw [hfac] at hirr
      rcases hirr.isUnit_or_isUnit rfl with h | h
      · have := natDegree_eq_zero_of_isUnit h
        rw [natDegree_X] at this; omega
      · have := natDegree_eq_zero_of_isUnit h
        have hd : (X + 1 : ℚ[X]).natDegree = 1 := by compute_degree!
        omega
    · intro h; norm_num at h
  · refine ⟨fun _ => rfl, fun _ => ?_⟩
    have hdeg : (X ^ 2 + C (1 : ℚ) * X + C 1 : ℚ[X]).natDegree = 2 := by
      simp only [map_one, one_mul]; compute_degree!
    refine (irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr ?_
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    have hval := (mem_roots (by
      intro h0
      have := congrArg natDegree h0
      rw [hdeg, natDegree_zero] at this
      norm_num at this)).mp hr
    simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_mul, eval_C] at hval
    nlinarith

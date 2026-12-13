import OMAStatements.S_mo_236113

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_236113.main := by
  intro K _ _
  refine ⟨?_, fun p => IsAlgClosed.splits p, fun p hp => IsAlgClosed.exists_root p hp⟩
  refine not_finite_iff_infinite.mp ?_
  intro hfin
  have _ : Fintype K := Fintype.ofFinite K
  let q : K[X] := ∏ a : K, (X - C a)
  have hq_deg : q.natDegree = Fintype.card K := by
    rw [natDegree_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)]
    simp
  have hcard : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨0⟩
  have hdeg_pos : 0 < (q + 1).natDegree := by
    have h1 : (1 : K[X]).natDegree < q.natDegree := by
      rw [natDegree_one, hq_deg]
      exact hcard
    rw [natDegree_add_eq_left_of_natDegree_lt h1, hq_deg]
    exact hcard
  have hdeg_ne : (q + 1).degree ≠ 0 := by
    intro h0
    have hnd : (q + 1).natDegree = 0 := natDegree_eq_of_degree_eq_some h0
    rw [hnd] at hdeg_pos
    exact Nat.lt_irrefl 0 hdeg_pos
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (q + 1) hdeg_ne
  rw [IsRoot.def, eval_add, eval_one, eval_prod] at hx
  have hprod : (∏ a : K, (X - C a).eval x) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ x) (by simp)
  rw [hprod, zero_add] at hx
  exact one_ne_zero hx

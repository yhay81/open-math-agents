import OMAStatements.S_mo_4672
import Mathlib

open OMA.S_mo_4672 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_4672.main := by
  intro p a hdeg
  have hne_sub : p - C a ≠ 0 := by
    intro h0
    have heq : p = C a := sub_eq_zero.mp h0
    rw [heq, natDegree_C] at hdeg
    omega
  have hne_add : p + C a ≠ 0 := by
    intro h0
    have heq : p = -C a := eq_neg_of_add_eq_zero_left h0
    rw [heq, natDegree_neg, natDegree_C] at hdeg
    omega
  have hsub_deg : (p - C a).natDegree ≤ p.natDegree := by
    calc (p - C a).natDegree ≤ max p.natDegree (C a).natDegree := natDegree_sub_le p (C a)
      _ = p.natDegree := by rw [natDegree_C]; omega
  have hadd_deg : (p + C a).natDegree ≤ p.natDegree := by
    calc (p + C a).natDegree ≤ max p.natDegree (C a).natDegree := natDegree_add_le p (C a)
      _ = p.natDegree := by rw [natDegree_C]; omega
  classical
  let T : Finset ℝ := (p - C a).roots.toFinset ∪ (p + C a).roots.toFinset
  have hsub : {x : ℝ | |p.eval x| = a} ⊆ (T : Set ℝ) := by
    intro x hx
    change |p.eval x| = a at hx
    rcases eq_or_eq_neg_of_abs_eq hx with h1 | h2
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
        ((mem_roots hne_sub).mpr (by simp [h1]))))
    · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
        ((mem_roots hne_add).mpr (by simp [h2]))))
  calc Set.ncard {x : ℝ | |p.eval x| = a}
      ≤ Set.ncard (T : Set ℝ) := Set.ncard_le_ncard hsub T.finite_toSet
    _ = T.card := Set.ncard_coe_finset T
    _ ≤ (p - C a).roots.toFinset.card + (p + C a).roots.toFinset.card := Finset.card_union_le _ _
    _ ≤ (p - C a).roots.card + (p + C a).roots.card :=
        Nat.add_le_add (Multiset.toFinset_card_le _) (Multiset.toFinset_card_le _)
    _ ≤ (p - C a).natDegree + (p + C a).natDegree :=
        Nat.add_le_add (card_roots' _) (card_roots' _)
    _ ≤ p.natDegree + p.natDegree := Nat.add_le_add hsub_deg hadd_deg
    _ = 2 * p.natDegree := by omega

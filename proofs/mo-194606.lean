import OMAStatements.S_mo_194606
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194606.main) := by
  intro h
  have h13 : primorial (Nat.nth Nat.Prime 12) ≤ 13 ^ 13 := h 13 (by norm_num)
  have hf41 : (Finset.range 41).filter Nat.Prime =
      {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hlt, hp⟩
      interval_cases p <;> first | tauto | exact absurd hp (by norm_num)
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        norm_num
  have hf42 : (Finset.range 42).filter Nat.Prime =
      {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41} := by
    rw [Finset.range_add_one, Finset.filter_insert]
    rw [if_pos (by norm_num : Nat.Prime 41), hf41]
    ext p
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hcount41 : Nat.count Nat.Prime 41 = 12 := by
    rw [Nat.count_eq_card_filter_range, hf41]
    norm_num
  have hge41 : 41 ≤ Nat.nth Nat.Prime 12 := by
    by_contra hlt
    push Not at hlt
    set m := Nat.nth Nat.Prime 12
    have hcnt : Nat.count Nat.Prime m = 12 := Nat.count_nth_of_infinite Nat.infinite_setOf_prime 12
    have hpr : Nat.Prime m := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime 12
    have hlt' : Nat.count Nat.Prime m < Nat.count Nat.Prime 41 := by
      rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
        exact ⟨by omega, hp.2⟩
      · intro heq
        have hm_in : m ∈ (Finset.range 41).filter Nat.Prime := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hpr⟩
        rw [← heq] at hm_in
        exact Nat.lt_irrefl m (Finset.mem_range.mp (Finset.mem_filter.mp hm_in).1)
    omega
  have hprim41 : primorial 41 = 304250263527210 := by
    rw [primorial, hf42]
    norm_num
  have hmono : primorial 41 ≤ primorial (Nat.nth Nat.Prime 12) := by
    rw [primorial, primorial]
    refine Finset.prod_le_prod_of_subset_of_one_le' ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨by omega, hp.2⟩
    · intro p hp _
      exact (Finset.mem_filter.mp hp).2.one_lt.le
  norm_num at h13
  omega

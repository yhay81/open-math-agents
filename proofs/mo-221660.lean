import OMAStatements.S_mo_221660

open OMA.S_mo_221660

private lemma coneMul_ne_zero_exists {A : Type*} [Ring A] {M N : ℕ → ℕ → A} {i j : ℕ}
    (h : coneMul M N i j ≠ 0) : ∃ k : ℕ, M i k ≠ 0 ∧ N k j ≠ 0 := by
  by_contra hall
  push Not at hall
  apply h
  unfold coneMul
  have hzero : ∀ k : ℕ, M i k * N k j = 0 := by
    intro k
    by_cases hm : M i k = 0
    · simp [hm]
    · simp [hall k hm]
  simp [hzero]

theorem OMA.solution : type_of% @OMA.S_mo_221660.main := by
  intro A _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M N hM hN
    constructor
    · intro i
      have hsub : {j : ℕ | coneMul M N i j ≠ 0} ⊆
          ⋃ k ∈ {k : ℕ | M i k ≠ 0}, {j : ℕ | N k j ≠ 0} := by
        intro j hj
        obtain ⟨k, hmk, hnk⟩ := coneMul_ne_zero_exists hj
        exact Set.mem_biUnion hmk hnk
      exact ((hM.1 i).biUnion fun k _ => hN.1 k).subset hsub
    · intro j
      have hsub : {i : ℕ | coneMul M N i j ≠ 0} ⊆
          ⋃ k ∈ {k : ℕ | N k j ≠ 0}, {i : ℕ | M i k ≠ 0} := by
        intro i hi
        obtain ⟨k, hmk, hnk⟩ := coneMul_ne_zero_exists hi
        exact Set.mem_biUnion hnk hmk
      exact ((hN.2 j).biUnion fun k _ => hM.2 k).subset hsub
  · intro M N hM hN
    constructor
    · have hsub : {p : ℕ × ℕ | coneMul M N p.1 p.2 ≠ 0} ⊆
          ⋃ q ∈ {q : ℕ × ℕ | N q.1 q.2 ≠ 0},
            (fun i => (i, q.2)) '' {i : ℕ | M i q.1 ≠ 0} := by
        rintro ⟨i, j⟩ hij
        obtain ⟨k, hmk, hnk⟩ := coneMul_ne_zero_exists hij
        exact Set.mem_biUnion (x := (k, j)) hnk ⟨i, hmk, rfl⟩
      exact (hN.biUnion fun q _ => (hM.2 q.1).image _).subset hsub
    · have hsub : {p : ℕ × ℕ | coneMul N M p.1 p.2 ≠ 0} ⊆
          ⋃ q ∈ {q : ℕ × ℕ | N q.1 q.2 ≠ 0},
            (fun j => (q.1, j)) '' {j : ℕ | M q.2 j ≠ 0} := by
        rintro ⟨i, j⟩ hij
        obtain ⟨k, hnk, hmk⟩ := coneMul_ne_zero_exists hij
        exact Set.mem_biUnion (x := (i, k)) hnk ⟨j, hmk, rfl⟩
      exact (hN.biUnion fun q _ => (hM.1 q.2).image _).subset hsub
  · constructor
    · intro i
      exact (Set.finite_singleton (i + 1)).subset fun j hj => by
        simp only [Set.mem_singleton_iff]
        by_contra hne
        exact hj (by simp [shift, hne])
    · intro j
      exact (Set.finite_singleton (j - 1)).subset fun i hi => by
        simp only [Set.mem_singleton_iff]
        by_contra hne
        have : j ≠ i + 1 := by omega
        exact hi (by simp [shift, this])
  · constructor
    · intro i
      exact (Set.finite_singleton (i - 1)).subset fun j hj => by
        simp only [Set.mem_singleton_iff]
        by_contra hne
        have : i ≠ j + 1 := by omega
        exact hj (by simp [shiftT, this])
    · intro j
      exact (Set.finite_singleton (j + 1)).subset fun i hi => by
        simp only [Set.mem_singleton_iff]
        by_contra hne
        exact hi (by simp [shiftT, hne])
  · funext i j
    unfold coneMul shift shiftT coneOne
    rw [finsum_eq_single _ (i + 1)]
    · by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    · intro k hk
      simp [hk]
  · have hsub : {p : ℕ × ℕ | coneOne A p.1 p.2 - coneMul (shiftT A) (shift A) p.1 p.2 ≠ 0} ⊆
        {(0, 0)} := by
      rintro ⟨i, j⟩ hij
      simp only [Set.mem_singleton_iff, Prod.mk.injEq]
      by_contra hne
      apply hij
      unfold coneMul shiftT shift coneOne
      cases i with
      | zero =>
        have hj0 : j ≠ 0 := fun h => hne ⟨rfl, h⟩
        simp [hj0.symm]
      | succ i =>
        rw [finsum_eq_single _ i]
        · by_cases hij' : i + 1 = j
          · subst hij'
            simp
          · have hne' : j ≠ i + 1 := Ne.symm hij'
            simp [hij', hne']
        · intro k hk
          simp [hk.symm]
    exact (Set.finite_singleton (0, 0)).subset hsub
  · intro hnt heq
    have h00 := congrFun (congrFun heq 0) 0
    have hL : coneMul (shift A) (shiftT A) 0 0 = (1 : A) := by
      unfold coneMul shift shiftT
      rw [finsum_eq_single _ 1]
      · simp
      · intro k hk
        simp [hk]
    have hR : coneMul (shiftT A) (shift A) 0 0 = (0 : A) := by
      unfold coneMul shiftT shift
      simp
    rw [hL, hR] at h00
    exact zero_ne_one h00.symm

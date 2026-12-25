import OMAStatements.S_mo_348907
import Mathlib

namespace Mo348907Aux

open OMA.S_mo_348907

def ballot2 (n rem : ℕ) (c0 c1 : ℕ) : List (List (Fin 2)) :=
  match rem with
  | 0 => if c0 == n && c1 == n then [[]] else []
  | r + 1 =>
    let b0 := if c0 < n && c0 < c1 then (ballot2 n r (c0 + 1) c1).map (0 :: ·) else []
    let b1 := if c1 < n then (ballot2 n r c0 (c1 + 1)).map (1 :: ·) else []
    b0 ++ b1

def ballot3 (n rem : ℕ) (c0 c1 c2 : ℕ) : List (List (Fin 3)) :=
  match rem with
  | 0 => if c0 == n && c1 == n && c2 == n then [[]] else []
  | r + 1 =>
    let b0 := if c0 < n && c0 < c1 then (ballot3 n r (c0 + 1) c1 c2).map (0 :: ·) else []
    let b1 := if c1 < n && c1 < c2 then (ballot3 n r c0 (c1 + 1) c2).map (1 :: ·) else []
    let b2 := if c2 < n then (ballot3 n r c0 c1 (c2 + 1)).map (2 :: ·) else []
    b0 ++ b1 ++ b2

private theorem mem_words_iff (d m : ℕ) (w : List (Fin d)) :
    w ∈ words d m ↔ w.length = m := by
  induction m generalizing w with
  | zero => simp [words]
  | succ m ih =>
    simp only [words, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨l, hl, s, rfl⟩
      simp [(ih l).mp hl]
    · intro hw
      have hne : w ≠ [] := by intro h; simp [h] at hw
      refine ⟨w.dropLast, (ih _).mpr (by simp [hw]), w.getLast hne, List.dropLast_append_getLast hne⟩

private theorem words_nodup (d m : ℕ) : (words d m).Nodup := by
  induction m with
  | zero => simp [words]
  | succ m ih =>
    simp only [words, List.nodup_flatMap]
    refine ⟨fun l _ => (List.nodup_finRange d).map fun s1 s2 h => by simpa using h,
      ih.imp_of_mem fun {l1 l2} _ _ hne => List.disjoint_left.mpr fun w h1 h2 => ?_⟩
    simp only [List.mem_map, List.mem_finRange, true_and] at h1 h2
    obtain ⟨s1, rfl⟩ := h1
    obtain ⟨s2, hEq⟩ := h2
    exact hne (by have := congrArg List.dropLast hEq; simpa using this.symm)

private theorem isPath_prefix_iff (d n : ℕ) (w : List (Fin d)) :
    isPath d n w = true ↔
      (∀ m ≤ w.length, ∀ j l : Fin d, j ≤ l → (w.take m).count j ≤ (w.take m).count l) ∧
      (∀ j : Fin d, w.count j = n) := by
  simp only [isPath, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.mem_finRange,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun m hm j l hjl => ?_, fun j => h2 j trivial⟩
    rcases h1 m (by omega) j trivial l trivial with hn | hle
    · exact absurd hjl hn
    · exact hle
  · rintro ⟨h1, h2⟩
    refine ⟨fun m hm j _ l _ => ?_, fun j _ => h2 j⟩
    by_cases hjl : j ≤ l
    · exact Or.inr (h1 m (by omega) j l hjl)
    · exact Or.inl hjl

private theorem count_take_cons (d : ℕ) (a x : Fin d) (l : List (Fin d)) (m : ℕ) :
    ((a :: l).take (m + 1)).count x = (if a = x then 1 else 0) + (l.take m).count x := by
  simp only [List.take_succ_cons, List.count_cons]
  by_cases h : a = x <;> simp [h] <;> omega

private theorem ballot2_spec (n rem c0 c1 : ℕ) (hc01 : c0 ≤ c1) (w : List (Fin 2)) :
    w ∈ ballot2 n rem c0 c1 ↔
      w.length = rem ∧ c0 + w.count 0 = n ∧ c1 + w.count 1 = n ∧
      (∀ m ≤ w.length, c0 + (w.take m).count 0 ≤ c1 + (w.take m).count 1) := by
  induction rem generalizing c0 c1 w with
  | zero =>
    simp only [ballot2, Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro h
      split_ifs at h with hcond
      · simp at h; subst h; simp [hcond.1, hcond.2, hc01]
      · simp at h
    · rintro ⟨hlen, h0, h1, _⟩
      have hw : w = [] := List.eq_nil_of_length_eq_zero hlen
      subst hw; simp at h0 h1; simp [h0, h1]
  | succ r ih =>
    simp only [ballot2, List.mem_append]
    constructor
    · rintro (h | h)
      · split_ifs at h with hc
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          simp only [List.mem_map] at h
          obtain ⟨t, ht, rfl⟩ := h
          obtain ⟨hl, h0, h1, hm⟩ := (ih (c0 + 1) c1 (by omega) t).mp ht
          refine ⟨by simp [hl], by simp; omega, by simp; omega, ?_⟩
          intro m hml
          cases m with
          | zero => simp; omega
          | succ m' =>
            have := hm m' (by simp at hml; omega)
            rw [count_take_cons, count_take_cons]; simp; omega
        · simp at h
      · split_ifs at h with hc
        · simp only [List.mem_map] at h
          obtain ⟨t, ht, rfl⟩ := h
          obtain ⟨hl, h0, h1, hm⟩ := (ih c0 (c1 + 1) (by omega) t).mp ht
          refine ⟨by simp [hl], by simp; omega, by simp; omega, ?_⟩
          intro m hml
          cases m with
          | zero => simp; omega
          | succ m' =>
            have := hm m' (by simp at hml; omega)
            rw [count_take_cons, count_take_cons]; simp; omega
        · simp at h
    · rintro ⟨hl, h0, h1, hm⟩
      cases w with
      | nil => simp at hl
      | cons a t =>
        have htl : t.length = r := by simpa using hl
        fin_cases a
        · left
          have h0c : c0 < n := by simp at h0; omega
          have h01 : c0 < c1 := by
            have := hm 1 (by simp); rw [count_take_cons, count_take_cons] at this; simp at this; omega
          simp only [show (decide (c0 < n) && decide (c0 < c1)) = true from by simp [h0c, h01],
            if_true, List.mem_map]
          refine ⟨t, (ih (c0 + 1) c1 (by omega) t).mpr ⟨htl, by simp at h0; omega,
            by simp at h1; omega, ?_⟩, rfl⟩
          intro m hmt
          have := hm (m + 1) (by simp; omega)
          rw [count_take_cons, count_take_cons] at this; simp at this; omega
        · right
          have h1c : c1 < n := by simp at h1; omega
          simp only [h1c, if_true, List.mem_map]
          refine ⟨t, (ih c0 (c1 + 1) (by omega) t).mpr ⟨htl, by simp at h0; omega,
            by simp at h1; omega, ?_⟩, rfl⟩
          intro m hmt
          have := hm (m + 1) (by simp; omega)
          rw [count_take_cons, count_take_cons] at this; simp at this; omega

private theorem ballot2_nodup (n rem c0 c1 : ℕ) : (ballot2 n rem c0 c1).Nodup := by
  induction rem generalizing c0 c1 with
  | zero => simp only [ballot2]; split_ifs <;> simp
  | succ r ih =>
    simp only [ballot2]
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · split_ifs
      · exact (ih (c0 + 1) c1).map fun _ _ h => (List.cons.inj h).2
      · exact List.nodup_nil
    · split_ifs
      · exact (ih c0 (c1 + 1)).map fun _ _ h => (List.cons.inj h).2
      · exact List.nodup_nil
    · intro a ha b hb hEq
      subst hEq
      split_ifs at ha with hc0
      · split_ifs at hb with hc1
        · simp only [List.mem_map] at ha hb
          obtain ⟨t1, _, rfl⟩ := ha
          obtain ⟨t2, _, hEq'⟩ := hb
          cases hEq'
        · simp at hb
      · simp at ha

private theorem fastN2_eq (n k : ℕ) :
    ((ballot2 n (2 * n) 0 0).filter fun w => asc w == k).length = N 2 n k := by
  have h1 : ((ballot2 n (2 * n) 0 0).filter fun w => asc w == k).Nodup :=
    (ballot2_nodup n (2 * n) 0 0).filter _
  have h2 : ((words 2 (2 * n)).filter fun w => isPath 2 n w && (asc w == k)).Nodup :=
    (words_nodup 2 (2 * n)).filter _
  have hfin : ((ballot2 n (2 * n) 0 0).filter fun w => asc w == k).toFinset =
      ((words 2 (2 * n)).filter fun w => isPath 2 n w && (asc w == k)).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true, ballot2_spec n (2 * n) 0 0 le_rfl,
      mem_words_iff, isPath_prefix_iff]
    constructor
    · rintro ⟨⟨hl, h0, h1', hm⟩, hasc⟩
      refine ⟨hl, ⟨?_, ?_⟩, hasc⟩
      · intro m hml j l hjl
        fin_cases j <;> fin_cases l
        · exact le_rfl
        · simpa using hm m hml
        · exact absurd hjl (by decide)
        · exact le_rfl
      · intro j; fin_cases j <;> simp_all
    · rintro ⟨hl, ⟨hm, hcnt⟩, hasc⟩
      refine ⟨⟨hl, by simpa using hcnt 0, by simpa using hcnt 1, fun m hml => by
        simpa using hm m hml 0 1 (by decide)⟩, hasc⟩
  rw [← List.toFinset_card_of_nodup h1, hfin, List.toFinset_card_of_nodup h2]
  rfl

private theorem ballot3_spec (n rem c0 c1 c2 : ℕ) (hc01 : c0 ≤ c1) (hc12 : c1 ≤ c2)
    (w : List (Fin 3)) :
    w ∈ ballot3 n rem c0 c1 c2 ↔
      w.length = rem ∧ c0 + w.count 0 = n ∧ c1 + w.count 1 = n ∧ c2 + w.count 2 = n ∧
      (∀ m ≤ w.length, c0 + (w.take m).count 0 ≤ c1 + (w.take m).count 1 ∧
        c1 + (w.take m).count 1 ≤ c2 + (w.take m).count 2) := by
  induction rem generalizing c0 c1 c2 w with
  | zero =>
    simp only [ballot3, Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro h
      split_ifs at h with hc
      · simp at h; subst h; simp [hc.1.1, hc.1.2, hc.2, hc01, hc12]
      · simp at h
    · rintro ⟨hlen, h0, h1, h2, _⟩
      have hw : w = [] := List.eq_nil_of_length_eq_zero hlen
      subst hw; simp at h0 h1 h2; simp [h0, h1, h2]
  | succ r ih =>
    simp only [ballot3, List.mem_append]
    constructor
    · rintro ((h | h) | h)
      · split_ifs at h with hc
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          simp only [List.mem_map] at h; obtain ⟨t, ht, rfl⟩ := h
          obtain ⟨hl, h0, h1, h2, hm⟩ := (ih (c0 + 1) c1 c2 (by omega) hc12 t).mp ht
          refine ⟨by simp [hl], by simp; omega, by simp; omega, by simp; omega, ?_⟩
          intro m hml; cases m with
          | zero => simp; omega
          | succ m' =>
            have := hm m' (by simp at hml; omega)
            rw [count_take_cons, count_take_cons, count_take_cons]; simp; omega
        · simp at h
      · split_ifs at h with hc
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          simp only [List.mem_map] at h; obtain ⟨t, ht, rfl⟩ := h
          obtain ⟨hl, h0, h1, h2, hm⟩ := (ih c0 (c1 + 1) c2 (by omega) (by omega) t).mp ht
          refine ⟨by simp [hl], by simp; omega, by simp; omega, by simp; omega, ?_⟩
          intro m hml; cases m with
          | zero => simp; omega
          | succ m' =>
            have := hm m' (by simp at hml; omega)
            rw [count_take_cons, count_take_cons, count_take_cons]; simp; omega
        · simp at h
      · split_ifs at h with hc
        · simp only [List.mem_map] at h; obtain ⟨t, ht, rfl⟩ := h
          obtain ⟨hl, h0, h1, h2, hm⟩ := (ih c0 c1 (c2 + 1) hc01 (by omega) t).mp ht
          refine ⟨by simp [hl], by simp; omega, by simp; omega, by simp; omega, ?_⟩
          intro m hml; cases m with
          | zero => simp; omega
          | succ m' =>
            have := hm m' (by simp at hml; omega)
            rw [count_take_cons, count_take_cons, count_take_cons]; simp; omega
        · simp at h
    · rintro ⟨hl, h0, h1, h2, hm⟩
      cases w with
      | nil => simp at hl
      | cons a t =>
        have htl : t.length = r := by simpa using hl
        fin_cases a
        · left; left
          have h0c : c0 < n := by simp at h0; omega
          have h01 : c0 < c1 := by
            have := (hm 1 (by simp)).1; rw [count_take_cons, count_take_cons] at this; simp at this; omega
          simp only [show (decide (c0 < n) && decide (c0 < c1)) = true from by simp [h0c, h01],
            if_true, List.mem_map]
          refine ⟨t, (ih (c0 + 1) c1 c2 (by omega) hc12 t).mpr ⟨htl, by simp at h0; omega,
            by simp at h1; omega, by simp at h2; omega, ?_⟩, rfl⟩
          intro m hmt
          have := hm (m + 1) (by simp; omega)
          rw [count_take_cons, count_take_cons, count_take_cons] at this; simp at this; omega
        · left; right
          have h1c : c1 < n := by simp at h1; omega
          have h12 : c1 < c2 := by
            have := (hm 1 (by simp)).2; rw [count_take_cons, count_take_cons] at this; simp at this; omega
          simp only [show (decide (c1 < n) && decide (c1 < c2)) = true from by simp [h1c, h12],
            if_true, List.mem_map]
          refine ⟨t, (ih c0 (c1 + 1) c2 (by omega) (by omega) t).mpr ⟨htl, by simp at h0; omega,
            by simp at h1; omega, by simp at h2; omega, ?_⟩, rfl⟩
          intro m hmt
          have := hm (m + 1) (by simp; omega)
          rw [count_take_cons, count_take_cons, count_take_cons] at this; simp at this; omega
        · right
          have h2c : c2 < n := by simp at h2; omega
          simp only [h2c, if_true, List.mem_map]
          refine ⟨t, (ih c0 c1 (c2 + 1) hc01 (by omega) t).mpr ⟨htl, by simp at h0; omega,
            by simp at h1; omega, by simp at h2; omega, ?_⟩, rfl⟩
          intro m hmt
          have := hm (m + 1) (by simp; omega)
          rw [count_take_cons, count_take_cons, count_take_cons] at this; simp at this; omega

private theorem ballot3_nodup (n rem c0 c1 c2 : ℕ) : (ballot3 n rem c0 c1 c2).Nodup := by
  induction rem generalizing c0 c1 c2 with
  | zero => simp only [ballot3]; split_ifs <;> simp
  | succ r ih =>
    simp only [ballot3]
    have h0 : (if c0 < n && c0 < c1 then (ballot3 n r (c0 + 1) c1 c2).map (0 :: ·) else []).Nodup := by
      split_ifs
      · exact (ih _ _ _).map fun _ _ h => (List.cons.inj h).2
      · exact List.nodup_nil
    have h1 : (if c1 < n && c1 < c2 then (ballot3 n r c0 (c1 + 1) c2).map (1 :: ·) else []).Nodup := by
      split_ifs
      · exact (ih _ _ _).map fun _ _ h => (List.cons.inj h).2
      · exact List.nodup_nil
    have h2 : (if c2 < n then (ballot3 n r c0 c1 (c2 + 1)).map (2 :: ·) else []).Nodup := by
      split_ifs
      · exact (ih _ _ _).map fun _ _ h => (List.cons.inj h).2
      · exact List.nodup_nil
    have hmem_map : ∀ (c : Bool) (a : Fin 3) (l : List (List (Fin 3))) (w : List (Fin 3)),
        w ∈ (if c then l.map (a :: ·) else []) → w.head? = some a := by
      intro c a l w hw
      cases c
      · simp at hw
      · simp only [if_true, List.mem_map] at hw
        obtain ⟨t, _, rfl⟩ := hw; rfl
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨h0, h1, fun u hu v hv hEq => by
        subst hEq
        have h1' := hmem_map _ 0 _ u hu
        have h2' := hmem_map _ 1 _ u hv
        simp [h1'] at h2'⟩, h2, fun u hu v hv hEq => by
      subst hEq
      have h2' : u.head? = some 2 := by
        by_cases hc : c2 < n
        · simp only [hc, if_true, List.mem_map] at hv; obtain ⟨t, _, rfl⟩ := hv; rfl
        · simp [hc] at hv
      rcases List.mem_append.mp hu with h | h
      · have h0' := hmem_map _ 0 _ u h; simp [h0'] at h2'
      · have h1' := hmem_map _ 1 _ u h; simp [h1'] at h2'⟩

private theorem fastN3_eq (n k : ℕ) :
    ((ballot3 n (3 * n) 0 0 0).filter fun w => asc w == k).length = N 3 n k := by
  have h1 : ((ballot3 n (3 * n) 0 0 0).filter fun w => asc w == k).Nodup :=
    (ballot3_nodup n (3 * n) 0 0 0).filter _
  have h2 : ((words 3 (3 * n)).filter fun w => isPath 3 n w && (asc w == k)).Nodup :=
    (words_nodup 3 (3 * n)).filter _
  have hfin : ((ballot3 n (3 * n) 0 0 0).filter fun w => asc w == k).toFinset =
      ((words 3 (3 * n)).filter fun w => isPath 3 n w && (asc w == k)).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_filter, Bool.and_eq_true,
      ballot3_spec n (3 * n) 0 0 0 le_rfl le_rfl, mem_words_iff, isPath_prefix_iff]
    constructor
    · rintro ⟨⟨hl, h0, h1', h2', hm⟩, hasc⟩
      refine ⟨hl, ⟨?_, ?_⟩, hasc⟩
      · intro m hml j l hjl
        have ⟨hm01, hm12⟩ := hm m hml
        simp at hm01 hm12
        fin_cases j <;> fin_cases l
        · exact le_rfl
        · exact hm01
        · exact le_trans hm01 hm12
        · exact absurd hjl (by decide)
        · exact le_rfl
        · exact hm12
        · exact absurd hjl (by decide)
        · exact absurd hjl (by decide)
        · exact le_rfl
      · intro j; fin_cases j <;> simp_all
    · rintro ⟨hl, ⟨hm, hcnt⟩, hasc⟩
      refine ⟨⟨hl, by simpa using hcnt 0, by simpa using hcnt 1, by simpa using hcnt 2, fun m hml =>
        ⟨by simpa using hm m hml 0 1 (by decide), by simpa using hm m hml 1 2 (by decide)⟩⟩, hasc⟩
  rw [← List.toFinset_card_of_nodup h1, hfin, List.toFinset_card_of_nodup h2]
  rfl

end Mo348907Aux

theorem OMA.solution : type_of% @OMA.S_mo_348907.main := by
  have h2 : ∀ n ∈ Finset.Icc 2 5, ∀ k ∈ Finset.range ((2 - 1) * (n - 1) + 1),
      (n + 2 - 1).choose 2 * ((Mo348907Aux.ballot2 n (2 * n) 0 0).filter fun w => OMA.S_mo_348907.asc w == k).length =
        ∑ h ∈ Finset.range 3, ((2 - 1) * (n - 1) - k + h).choose h * (n + k + 2 - h - 1).choose (2 - h) *
          (if h ≤ k then ((Mo348907Aux.ballot2 (n - 1) (2 * (n - 1)) 0 0).filter fun w => OMA.S_mo_348907.asc w == k - h).length else 0) := by
    decide +kernel
  have h3 : ∀ n ∈ Finset.Icc 2 2, ∀ k ∈ Finset.range ((3 - 1) * (n - 1) + 1),
      (n + 3 - 1).choose 3 * ((Mo348907Aux.ballot3 n (3 * n) 0 0 0).filter fun w => OMA.S_mo_348907.asc w == k).length =
        ∑ h ∈ Finset.range 4, ((3 - 1) * (n - 1) - k + h).choose h * (n + k + 3 - h - 1).choose (3 - h) *
          (if h ≤ k then ((Mo348907Aux.ballot3 (n - 1) (3 * (n - 1)) 0 0 0).filter fun w => OMA.S_mo_348907.asc w == k - h).length else 0) := by
    decide +kernel
  refine ⟨?_, ?_⟩
  · intro n hn k hk
    simp_rw [← Mo348907Aux.fastN2_eq]
    exact h2 n hn k hk
  · intro n hn k hk
    simp_rw [← Mo348907Aux.fastN3_eq]
    exact h3 n hn k hk

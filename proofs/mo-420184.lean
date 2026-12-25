import OMAStatements.S_mo_420184
import Mathlib

open OMA.S_mo_420184

private def okMask (n : ℕ) (m : ℕ) : Bool :=
  (List.range (2 ^ n)).all fun a =>
    !m.testBit a ||
      (((List.range (2 ^ n)).filter fun b => m.testBit b && (a &&& b == a)).length % 2 == 1)

private def countMask (n : ℕ) : ℕ :=
  ((List.range (2 ^ (2 ^ n))).filter (okMask n)).length

private def bitsOf (n : ℕ) (X : Finset (Fin n)) : ℕ :=
  ∑ i ∈ X, 2 ^ i.val

private def setOfBits (n : ℕ) (a : ℕ) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter (fun i => a.testBit i.val)

private lemma sum_two_pow_fin (m : ℕ) : ∑ i : Fin m, 2 ^ i.val = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [ih, pow_succ]
    omega

private lemma add_eq_or_of_and_zero : ∀ a b : ℕ, (a &&& b) = 0 → a + b = a ||| b := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b hdisj
    by_cases ha : a = 0
    · subst ha; simp
    · have hb : (a / 2 &&& b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro k
        have h := congr_arg (fun x => x.testBit (k + 1)) hdisj
        rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_succ, Nat.testBit_succ] at h
        rw [Nat.testBit_and, Nat.zero_testBit]
        exact h
      have hbit0 : (a % 2) + (b % 2) < 2 := by
        have h := congr_arg (fun x => x.testBit 0) hdisj
        rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_zero, Nat.testBit_zero] at h
        rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1 <;>
          simp_all
      have hrec := ih (a / 2) (by omega) (b / 2) hb
      apply Nat.eq_of_testBit_eq
      intro k
      cases k with
      | zero =>
        rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1 <;>
          simp_all <;> omega
      | succ k =>
        rw [Nat.testBit_succ, Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ]
        have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
        rw [hdiv, hrec, Nat.testBit_or]

private lemma bitsOf_lt (n : ℕ) (X : Finset (Fin n)) : bitsOf n X < 2 ^ n := by
  unfold bitsOf
  have h1 : ∑ i ∈ X, 2 ^ i.val ≤ ∑ i : Fin n, 2 ^ i.val :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have h2 := sum_two_pow_fin n
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

private lemma testBit_bitsOf (n : ℕ) (X : Finset (Fin n)) (i : Fin n) :
    (bitsOf n X).testBit i.val = decide (i ∈ X) := by
  have hsum : ∀ (S : Finset (Fin n)) (k : ℕ),
      (∑ j ∈ S, 2 ^ j.val).testBit k = decide (∃ j ∈ S, j.val = k) := by
    intro S
    induction S using Finset.cons_induction with
    | empty => intro k; simp
    | cons a s ha ih =>
      intro k
      rw [Finset.sum_cons]
      have hdisj : (2 ^ a.val &&& ∑ j ∈ s, 2 ^ j.val) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro t
        rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit, ih]
        by_cases ht : a.val = t
        · subst ht
          simp only [decide_true, Bool.true_and, decide_eq_false_iff_not]
          rintro ⟨j, hj, hjeq⟩
          exact ha (Fin.ext hjeq ▸ hj)
        · simp [ht]
      rw [add_eq_or_of_and_zero _ _ hdisj]
      rw [Nat.testBit_or, Nat.testBit_two_pow, ih]
      by_cases ht : a.val = k
      · subst ht; simp
      · simp [ht, show ∀ j, j.val = k → j ≠ a from fun j hj hja => ht (hja ▸ hj)]
  unfold bitsOf
  rw [hsum]
  by_cases hi : i ∈ X
  · simp [hi, show ∃ j ∈ X, j.val = i.val from ⟨i, hi, rfl⟩]
  · simp only [hi, decide_false, decide_eq_false_iff_not]
    rintro ⟨j, hj, hjeq⟩
    exact hi (Fin.ext hjeq ▸ hj)

private lemma setOfBits_bitsOf (n : ℕ) (X : Finset (Fin n)) : setOfBits n (bitsOf n X) = X := by
  ext i
  simp [setOfBits, testBit_bitsOf]

private lemma bitsOf_setOfBits (n : ℕ) (a : ℕ) (ha : a < 2 ^ n) :
    bitsOf n (setOfBits n a) = a := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · have := testBit_bitsOf n (setOfBits n a) ⟨k, hk⟩
    simpa [setOfBits] using this
  · have h1 : (bitsOf n (setOfBits n a)).testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsOf_lt n _) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h2 : a.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [h1, h2]

private lemma subset_iff_and (n : ℕ) (X Y : Finset (Fin n)) :
    X ⊆ Y ↔ (bitsOf n X &&& bitsOf n Y) = bitsOf n X := by
  constructor
  · intro hsub
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    by_cases hk : k < n
    · simp only [testBit_bitsOf n X ⟨k, hk⟩, testBit_bitsOf n Y ⟨k, hk⟩]
      by_cases hX : (⟨k, hk⟩ : Fin n) ∈ X
      · simp [hX, hsub hX]
      · simp [hX]
    · have h1 : (bitsOf n X).testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsOf_lt n X) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [h1]
  · intro heq i hi
    have ht := congr_arg (fun x => x.testBit i.val) heq
    rw [Nat.testBit_and, testBit_bitsOf, testBit_bitsOf] at ht
    simp [hi] at ht
    exact ht

private lemma card_F_eq_countMask (n : ℕ) : (F n).card = countMask n := by
  unfold countMask
  have hnodup : ((List.range (2 ^ (2 ^ n))).filter (okMask n)).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  let famToMask : Finset (Finset (Fin n)) → ℕ := fun S => ∑ X ∈ S, 2 ^ bitsOf n X
  have hbits_inj : Function.Injective (bitsOf n) := fun X Y h => by
    rw [← setOfBits_bitsOf n X, ← setOfBits_bitsOf n Y, h]
  have hmask_lt : ∀ S : Finset (Finset (Fin n)), famToMask S < 2 ^ (2 ^ n) := by
    intro S
    have h1 : ∑ X ∈ S, 2 ^ bitsOf n X ≤ ∑ a : Fin (2 ^ n), 2 ^ a.val := by
      have : ∑ X ∈ S, 2 ^ bitsOf n X =
          ∑ a ∈ S.image (fun X => (⟨bitsOf n X, bitsOf_lt n X⟩ : Fin (2 ^ n))), 2 ^ a.val := by
        rw [Finset.sum_image]
        intro X _ Y _ h; exact hbits_inj (congr_arg Fin.val h)
      rw [this]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have h2 : ∑ a : Fin (2 ^ n), 2 ^ a.val = 2 ^ (2 ^ n) - 1 := sum_two_pow_fin (2 ^ n)
    have hpos : 1 ≤ 2 ^ (2 ^ n) := Nat.one_le_two_pow
    change ∑ X ∈ S, 2 ^ bitsOf n X < 2 ^ (2 ^ n)
    omega
  have htest_fam : ∀ (S : Finset (Finset (Fin n))) (a : ℕ),
      (famToMask S).testBit a = decide (∃ X ∈ S, bitsOf n X = a) := by
    intro S
    induction S using Finset.cons_induction with
    | empty => intro a; simp [famToMask]
    | cons X s hX ih =>
      intro a
      have hstep : famToMask (Finset.cons X s hX) = 2 ^ bitsOf n X + famToMask s := by
        dsimp only [famToMask]; exact Finset.sum_cons hX
      rw [hstep]
      have hdisj : (2 ^ bitsOf n X &&& famToMask s) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro t
        rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit, ih]
        by_cases ht : bitsOf n X = t
        · subst ht
          simp only [decide_true, Bool.true_and, decide_eq_false_iff_not]
          rintro ⟨Y, hY, hYeq⟩
          exact hX (hbits_inj hYeq ▸ hY)
        · simp [ht]
      rw [add_eq_or_of_and_zero _ _ hdisj, Nat.testBit_or, Nat.testBit_two_pow, ih]
      by_cases ht : bitsOf n X = a
      · subst ht; simp
      · simp [ht, show ∀ Y, bitsOf n Y = a → Y ≠ X from fun Y hY hYX => ht (hYX ▸ hY)]
  have hfam_inj : Function.Injective famToMask := by
    intro S T h
    ext X
    have ht := congr_arg (fun x => x.testBit (bitsOf n X)) h
    rw [htest_fam, htest_fam] at ht
    simp only [decide_eq_decide] at ht
    constructor
    · intro hX; obtain ⟨Y, hY, hYeq⟩ := ht.mp ⟨X, hX, rfl⟩; exact hbits_inj hYeq ▸ hY
    · intro hX; obtain ⟨Y, hY, hYeq⟩ := ht.mpr ⟨X, hX, rfl⟩; exact hbits_inj hYeq ▸ hY
  have hsup_card : ∀ (S : Finset (Finset (Fin n))) (X : Finset (Fin n)),
      ((List.range (2 ^ n)).filter fun b =>
          (famToMask S).testBit b && (bitsOf n X &&& b == bitsOf n X)).length =
        (S.filter (fun Y => X ⊆ Y)).card := by
    intro S X
    have hnd : ((List.range (2 ^ n)).filter fun b =>
        (famToMask S).testBit b && (bitsOf n X &&& b == bitsOf n X)).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    refine (Finset.card_bij (fun Y _ => bitsOf n Y) ?_ (fun a _ b _ h => hbits_inj h) ?_).symm
    · intro Y hY
      rcases Finset.mem_filter.mp hY with ⟨hYS, hXY⟩
      rw [List.mem_toFinset, List.mem_filter, List.mem_range]
      refine ⟨bitsOf_lt n Y, ?_⟩
      simp only [Bool.and_eq_true, beq_iff_eq, htest_fam]
      exact ⟨decide_eq_true ⟨Y, hYS, rfl⟩, (subset_iff_and n X Y).mp hXY⟩
    · intro b hb
      rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hb
      rcases hb with ⟨_, hcond⟩
      simp only [Bool.and_eq_true, beq_iff_eq, htest_fam] at hcond
      obtain ⟨Y, hYS, rfl⟩ := of_decide_eq_true hcond.1
      exact ⟨Y, Finset.mem_filter.mpr ⟨hYS, (subset_iff_and n X Y).mpr hcond.2⟩, rfl⟩
  refine Finset.card_bij (fun S _ => famToMask S) ?_ (fun a _ b _ h => hfam_inj h) ?_
  · intro S hS
    have hodd : ∀ X ∈ S, Odd ((S.filter (fun Y => X ⊆ Y)).card) := (Finset.mem_filter.mp hS).2
    rw [List.mem_toFinset, List.mem_filter, List.mem_range]
    refine ⟨hmask_lt S, ?_⟩
    unfold okMask
    rw [List.all_eq_true]
    intro a _
    by_cases hbit : (famToMask S).testBit a = true
    · rw [hbit]
      simp only [Bool.not_true, Bool.false_or, beq_iff_eq]
      rw [htest_fam] at hbit
      obtain ⟨X, hXS, rfl⟩ := of_decide_eq_true hbit
      rw [hsup_card S X]
      obtain ⟨k, hk⟩ := hodd X hXS
      omega
    · simp [Bool.eq_false_iff.mpr hbit]
  · intro m hm
    rw [List.mem_toFinset, List.mem_filter, List.mem_range] at hm
    rcases hm with ⟨hmlt, hok⟩
    let S : Finset (Finset (Fin n)) :=
      ((Finset.range (2 ^ n)).filter (fun a => m.testBit a)).image (setOfBits n)
    have hmeq : famToMask S = m := by
      apply Nat.eq_of_testBit_eq
      intro a
      rw [htest_fam]
      by_cases ha : a < 2 ^ n
      · apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨X, hXS, hXa⟩
          rcases Finset.mem_image.mp hXS with ⟨a', ha', rfl⟩
          have ha'lt : a' < 2 ^ n := Finset.mem_range.mp (Finset.mem_filter.mp ha').1
          have hbit : m.testBit a' = true := (Finset.mem_filter.mp ha').2
          rw [bitsOf_setOfBits n a' ha'lt] at hXa
          exact hXa ▸ hbit
        · intro hbit
          refine ⟨setOfBits n a, Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, hbit⟩, rfl⟩,
            bitsOf_setOfBits n a ha⟩
      · have h1 : m.testBit a = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hmlt (Nat.pow_le_pow_right (by norm_num) (by omega)))
        rw [h1]
        simp only [decide_eq_false_iff_not]
        rintro ⟨X, _, hXa⟩
        have := bitsOf_lt n X; omega
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hmeq⟩
    intro X hXS
    rcases Finset.mem_image.mp hXS with ⟨a, ha, rfl⟩
    have halt : a < 2 ^ n := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hbit : m.testBit a = true := (Finset.mem_filter.mp ha).2
    unfold okMask at hok
    rw [List.all_eq_true] at hok
    have ha_ok := hok a (List.mem_range.mpr halt)
    rw [hbit] at ha_ok
    simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at ha_ok
    rw [← bitsOf_setOfBits n a halt] at ha_ok
    have hcard := hsup_card S (setOfBits n a)
    rw [hmeq] at hcard
    rw [hcard] at ha_ok
    exact Nat.odd_iff.mpr ha_ok

private lemma okMask_c0 : ((List.range 64).filter (fun k => okMask 3 k)).length = 21 := by decide
private lemma okMask_c1 : ((List.range 64).filter (fun k => okMask 3 (64 + k))).length = 21 := by decide
private lemma okMask_c2 : ((List.range 64).filter (fun k => okMask 3 (128 + k))).length = 1 := by decide
private lemma okMask_c3 : ((List.range 64).filter (fun k => okMask 3 (192 + k))).length = 0 := by decide

theorem OMA.solution : type_of% @OMA.S_mo_420184.main := by
  rw [card_F_eq_countMask 0, card_F_eq_countMask 1, card_F_eq_countMask 2, card_F_eq_countMask 3]
  refine ⟨by decide, by decide, by decide, ?_⟩
  have hsplit : countMask 3 =
      ((List.range 64).filter (fun k => okMask 3 k)).length +
      ((List.range 64).filter (fun k => okMask 3 (64 + k))).length +
      ((List.range 64).filter (fun k => okMask 3 (128 + k))).length +
      ((List.range 64).filter (fun k => okMask 3 (192 + k))).length := by
    unfold countMask
    rw [show 2 ^ (2 ^ 3) = 256 by norm_num]
    have happ : ∀ a b : ℕ, List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
      intro a b
      rw [List.range_add]
    have h1 := happ 192 64
    have h2 := happ 128 64
    have h3 := happ 64 64
    rw [show 256 = 192 + 64 by norm_num, h1, show 192 = 128 + 64 by norm_num, h2,
        show 128 = 64 + 64 by norm_num, h3]
    simp only [List.filter_append, List.length_append, List.filter_map, List.length_map,
      Function.comp_def]
  rw [hsplit, okMask_c0, okMask_c1, okMask_c2, okMask_c3]

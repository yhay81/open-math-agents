import OMAStatements.S_mo_448180
import Mathlib

open OMA.S_mo_448180

private def descMaskFrom : ℕ → List ℕ → ℕ
  | _, [] => 0
  | _, [_] => 0
  | j, a :: b :: rest => (if b < a then 2 ^ j else 0) + descMaskFrom (j + 1) (b :: rest)

private lemma dvd_descMaskFrom (j : ℕ) (l : List ℕ) : 2 ^ j ∣ descMaskFrom j l := by
  induction l generalizing j with
  | nil => simp [descMaskFrom]
  | cons a rest ih =>
    cases rest with
    | nil => simp [descMaskFrom]
    | cons b tail =>
      simp only [descMaskFrom]
      exact dvd_add (by split_ifs <;> simp)
        (dvd_trans (pow_dvd_pow 2 (Nat.le_succ j)) (ih (j + 1)))

private lemma testBit_mul_pow_add (r q b k : ℕ) (hb : b < 2 ^ r) :
    (b + 2 ^ r * q).testBit k = if k < r then b.testBit k else q.testBit (k - r) := by
  have h2r : 0 < 2 ^ r := Nat.two_pow_pos r
  split_ifs with hkr
  · have h2k : 2 ^ k ∣ 2 ^ r := pow_dvd_pow 2 (by omega)
    rcases h2k with ⟨t, ht⟩
    have ht_even : 2 ∣ t := by
      have h1 : 2 ^ (k + 1) ∣ 2 ^ r := pow_dvd_pow 2 (by omega)
      rw [ht, pow_succ] at h1
      rcases h1 with ⟨u, hu⟩
      have : 2 ^ k * t = 2 ^ k * (2 * u) := by linarith
      exact ⟨u, Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) this⟩
    rcases ht_even with ⟨u, rfl⟩
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    rw [show b + 2 ^ r * q = b + 2 ^ k * (2 * (u * q)) by rw [ht]; ring,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.add_mul_mod_self_left]
  · have hkr' : r ≤ k := by omega
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    rw [show k = r + (k - r) by omega, pow_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ h2r, Nat.div_eq_of_lt hb, zero_add, Nat.add_sub_cancel_left]

private lemma testBit_descMaskFrom (j : ℕ) (l : List ℕ) (k : ℕ) :
    (descMaskFrom j l).testBit k =
      decide (j ≤ k ∧ k - j + 1 < l.length ∧ l.getD (k - j + 1) 0 < l.getD (k - j) 0) := by
  induction l generalizing j k with
  | nil => simp [descMaskFrom]
  | cons a rest ih =>
    cases rest with
    | nil => simp [descMaskFrom]
    | cons b tail =>
      simp only [descMaskFrom]
      rcases dvd_descMaskFrom (j + 1) (b :: tail) with ⟨q, hq⟩
      have hb_lt : (if b < a then 2 ^ j else 0) < 2 ^ (j + 1) := by
        split_ifs <;> (have := Nat.two_pow_pos j; rw [pow_succ]; omega)
      have htb := testBit_mul_pow_add (j + 1) q (if b < a then 2 ^ j else 0) k hb_lt
      rw [← hq] at htb
      rw [htb]
      by_cases hkj : k < j
      · rw [if_pos (by omega)]
        have h1 : (if b < a then 2 ^ j else 0).testBit k = false := by
          split_ifs
          · rw [Nat.testBit_two_pow]; simp [show j ≠ k by omega]
          · simp
        rw [h1]; simp [show ¬ j ≤ k by omega]
      · by_cases heq : k = j
        · subst heq
          rw [if_pos (by omega)]
          split_ifs with hba
          · rw [Nat.testBit_two_pow]; simp [hba]
          · simp [hba]
        · rw [if_neg (by omega)]
          have hqtb := testBit_mul_pow_add (j + 1) q 0 k (Nat.two_pow_pos (j + 1))
          simp only [zero_add, if_neg (show ¬ k < j + 1 by omega)] at hqtb
          rw [← hqtb, ← hq, ih (j + 1) k]
          simp only [decide_eq_decide]
          have hidx : k - j = (k - (j + 1)) + 1 := by omega
          rw [hidx]
          simp [List.length_cons]
          omega

private lemma descMaskFrom_add_le (j : ℕ) (l : List ℕ) (hl : l ≠ []) :
    descMaskFrom j l + 2 ^ j ≤ 2 ^ (j + (l.length - 1)) := by
  induction l generalizing j with
  | nil => exact absurd rfl hl
  | cons a rest ih =>
    cases rest with
    | nil => simp [descMaskFrom]
    | cons b tail =>
      simp only [descMaskFrom, List.length_cons]
      have h1 : (if b < a then 2 ^ j else 0) ≤ 2 ^ j := by
        split_ifs
        · exact le_rfl
        · exact Nat.zero_le _
      have h2 := ih (j + 1) (List.cons_ne_nil b tail)
      simp only [List.length_cons] at h2
      have heq1 : j + 1 + (tail.length + 1 - 1) = j + (tail.length + 1) := by omega
      have heq2 : j + (tail.length + 1 + 1 - 1) = j + (tail.length + 1) := by omega
      rw [heq1] at h2
      rw [heq2]
      have hp : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; omega
      omega

private lemma descMaskFrom_lt (j : ℕ) (l : List ℕ) :
    descMaskFrom j l < 2 ^ (j + (l.length - 1)) := by
  cases l with
  | nil => simp [descMaskFrom]
  | cons a rest =>
    have h := descMaskFrom_add_le j (a :: rest) (List.cons_ne_nil a rest)
    have hp : 0 < 2 ^ j := by positivity
    omega

private lemma descSet_eq_iff_mask {n : ℕ} (l : List ℕ) (hl : l.length = n) (m : ℕ) :
    (descSet n l = (Finset.Icc 1 (n - 1)).filter (fun i => m.testBit (i - 1))) ↔
      (∀ i, 1 ≤ i → i ≤ n - 1 → m.testBit (i - 1) = (descMaskFrom 0 l).testBit (i - 1)) := by
  simp only [Finset.ext_iff, descSet, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro h i hi1 hi2
    have := h i
    simp only [hi1, hi2, and_self, true_and] at this
    rw [testBit_descMaskFrom, hl]
    simp only [Nat.zero_le, Nat.sub_zero, true_and, show i - 1 + 1 = i by omega,
      show i < n by omega]
    by_cases hlt : l.getD i 0 < l.getD (i - 1) 0
    · rw [decide_eq_true hlt, this.mp hlt]
    · rw [decide_eq_false hlt]
      cases hm : m.testBit (i - 1)
      · rfl
      · exact absurd (this.mpr hm) hlt
  · intro h i
    constructor
    · rintro ⟨⟨hi1, hi2⟩, hlt⟩
      refine ⟨⟨hi1, hi2⟩, ?_⟩
      rw [h i hi1 hi2, testBit_descMaskFrom, hl]
      simp [show i - 1 + 1 = i by omega, show i < n by omega]
      exact hlt
    · rintro ⟨⟨hi1, hi2⟩, hm⟩
      refine ⟨⟨hi1, hi2⟩, ?_⟩
      rw [h i hi1 hi2, testBit_descMaskFrom, hl] at hm
      simp [show i - 1 + 1 = i by omega, show i < n by omega] at hm
      exact hm

private lemma beta_eq_maskCount (n m : ℕ) (hm : m < 2 ^ (n - 1)) :
    beta n ((Finset.Icc 1 (n - 1)).filter (fun i => m.testBit (i - 1))) =
      ((List.range n).permutations'.filter (fun l => decide (descMaskFrom 0 l = m))).length := by
  simp only [beta]
  congr 1
  apply List.filter_congr
  intro l hl
  have hperm : l.Perm (List.range n) := List.mem_permutations'.mp hl
  have hlen : l.length = n := by rw [hperm.length_eq, List.length_range]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  rw [descSet_eq_iff_mask l hlen m]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < n - 1
    · simpa using (h (k + 1) (by omega) (by omega)).symm
    · have h1 : (descMaskFrom 0 l).testBit k = false := by
        apply Nat.testBit_eq_false_of_lt
        have hd := descMaskFrom_lt 0 l
        rw [hlen, zero_add] at hd
        exact lt_of_lt_of_le hd (Nat.pow_le_pow_right (by omega) (by omega))
      have h2 : m.testBit k = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h1, h2]
  · intro h i _ _
    rw [h]

private lemma descMaskFrom_append_singleton (j : ℕ) (q : List ℕ) (s : ℕ) (hq : q ≠ []) :
    descMaskFrom j (q ++ [s]) =
      descMaskFrom j q + (if s < q.getD (q.length - 1) 0 then 2 ^ (j + q.length - 1) else 0) := by
  induction q generalizing j with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil => simp [descMaskFrom]
    | cons b tail =>
      simp only [List.cons_append, descMaskFrom, List.length_cons]
      rw [← List.cons_append, ih (j + 1) (List.cons_ne_nil b tail)]
      have heq : j + 1 + (b :: tail).length - 1 = j + (tail.length + 1 + 1) - 1 := by simp; omega
      have heq2 : (b :: tail).length - 1 = tail.length := by simp
      have heq3 : tail.length + 1 + 1 - 1 = tail.length + 1 := by omega
      rw [heq, heq2, heq3]
      simp only [List.getD_cons_succ]
      omega

private def bump (s x : ℕ) : ℕ := if x < s then x else x + 1
private def unbump (s y : ℕ) : ℕ := if y < s then y else y - 1

private lemma bump_lt_iff (s x y : ℕ) : bump s x < bump s y ↔ x < y := by
  unfold bump; split_ifs <;> omega

private lemma unbump_bump (s x : ℕ) : unbump s (bump s x) = x := by
  unfold bump unbump; split_ifs <;> omega

private lemma bump_unbump (s y : ℕ) (hy : y ≠ s) : bump s (unbump s y) = y := by
  unfold bump unbump; split_ifs <;> omega

private lemma bump_ne (s x : ℕ) : bump s x ≠ s := by
  unfold bump; split_ifs <;> omega

private lemma bump_lt_succ {k s x : ℕ} (hx : x < k) : bump s x < k + 1 := by
  unfold bump; split_ifs <;> omega

private lemma unbump_lt {k s y : ℕ} (hs : s < k + 1) (hy : y < k + 1) (hne : y ≠ s) :
    unbump s y < k := by
  unfold unbump
  split_ifs with h <;> omega

private lemma descMaskFrom_map_bump (j s : ℕ) (q : List ℕ) :
    descMaskFrom j (q.map (bump s)) = descMaskFrom j q := by
  induction q generalizing j with
  | nil => simp [descMaskFrom]
  | cons a rest ih =>
    cases rest with
    | nil => simp [descMaskFrom]
    | cons b tail =>
      simp only [List.map_cons, descMaskFrom, bump_lt_iff]
      rw [← List.map_cons, ih]

private lemma nodup_range_permutations' (k : ℕ) : (List.range k).permutations'.Nodup :=
  (List.permutations_perm_permutations' (List.range k)).nodup_iff.mp
    (List.nodup_permutations (List.range k) List.nodup_range)

private lemma perm_map_bump_append {k s : ℕ} (hs : s < k + 1) (q : List ℕ)
    (hq : q.Perm (List.range k)) :
    (q.map (bump s) ++ [s]).Perm (List.range (k + 1)) := by
  have hnd_q : q.Nodup := hq.nodup_iff.mpr List.nodup_range
  have hnd_b : (q.map (bump s)).Nodup := hnd_q.map fun x y hxy => by
    have := congrArg (unbump s) hxy
    simpa [unbump_bump] using this
  have hns : s ∉ q.map (bump s) := by
    intro hmem; rcases List.mem_map.mp hmem with ⟨x, _, hx⟩
    exact bump_ne s x hx
  have hnd : (q.map (bump s) ++ [s]).Nodup := by
    rw [List.nodup_append]
    exact ⟨hnd_b, List.nodup_singleton s, fun x hx y hy hxy => by
      simp only [List.mem_singleton] at hy; subst hy; subst hxy; exact hns hx⟩
  rw [List.perm_ext_iff_of_nodup hnd List.nodup_range]
  intro y
  simp only [List.mem_append, List.mem_map, List.mem_singleton, List.mem_range]
  constructor
  · rintro (⟨x, hx, rfl⟩ | rfl)
    · exact bump_lt_succ (List.mem_range.mp (hq.subset hx))
    · exact hs
  · intro hy
    by_cases hys : y = s
    · exact Or.inr hys
    · left
      refine ⟨unbump s y, ?_, bump_unbump s y hys⟩
      exact hq.mem_iff.mpr (List.mem_range.mpr (unbump_lt hs hy hys))

private lemma perm_unbump_init {k s : ℕ} (p : List ℕ) (hp : (p ++ [s]).Perm (List.range (k + 1))) :
    s < k + 1 ∧ (p.map (unbump s)).Perm (List.range k) := by
  have hs : s < k + 1 := List.mem_range.mp (hp.subset (by simp))
  have hnd_ps : (p ++ [s]).Nodup := hp.nodup_iff.mpr List.nodup_range
  rw [List.nodup_append] at hnd_ps
  rcases hnd_ps with ⟨hnd_p, _, hdisj⟩
  have hne_s : ∀ y ∈ p, y ≠ s := fun y hy hys => hdisj y hy s (by simp) hys
  have hnd_u : (p.map (unbump s)).Nodup := hnd_p.map_on fun y1 hy1 y2 hy2 h => by
    have := congrArg (bump s) h
    rwa [bump_unbump s y1 (hne_s y1 hy1), bump_unbump s y2 (hne_s y2 hy2)] at this
  refine ⟨hs, ?_⟩
  rw [List.perm_ext_iff_of_nodup hnd_u List.nodup_range]
  intro x
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : y < k + 1 := List.mem_range.mp (hp.subset (by simp [hy]))
    exact unbump_lt hs hy' (hne_s y hy)
  · intro hx
    have hbx : bump s x < k + 1 := bump_lt_succ hx
    have hmem := hp.mem_iff.mpr (List.mem_range.mpr hbx)
    simp only [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hmem | hEq
    · exact ⟨bump s x, hmem, unbump_bump s x⟩
    · exact absurd hEq (bump_ne s x)

private lemma perm_expand_last (k : ℕ) :
    ((List.range (k + 1)).permutations').Perm
      ((List.range (k + 1)).flatMap (fun s =>
        (List.range k).permutations'.map (fun q => q.map (bump s) ++ [s]))) := by
  have hnd_lhs : (List.range (k + 1)).permutations'.Nodup := nodup_range_permutations' (k + 1)
  have hnd_rhs : ((List.range (k + 1)).flatMap (fun s =>
      (List.range k).permutations'.map (fun q => q.map (bump s) ++ [s]))).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro s _
      apply (nodup_range_permutations' k).map
      intro q1 q2 heq
      have hmap : q1.map (bump s) = q2.map (bump s) := List.append_cancel_right heq
      have := congrArg (List.map (unbump s)) hmap
      simpa [List.map_map, Function.comp_def, unbump_bump] using this
    · refine List.nodup_range.pairwise_of_forall_ne fun s1 _ s2 _ hne => ?_
      rw [Function.onFun, List.disjoint_iff_ne]
      intro l1 hl1 l2 hl2 hEq
      simp only [List.mem_map] at hl1 hl2
      rcases hl1 with ⟨q1, _, rfl⟩
      rcases hl2 with ⟨q2, _, rfl⟩
      have hlast := congrArg List.getLast? hEq
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
        Option.some.injEq] at hlast
      exact hne hlast
  rw [List.perm_ext_iff_of_nodup hnd_lhs hnd_rhs]
  intro l
  simp only [List.mem_permutations', List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · intro hl
    have hlen : l.length = k + 1 := by rw [hl.length_eq, List.length_range]
    have hne : l ≠ [] := by intro h; simp [h] at hlen
    let p := l.dropLast
    let s := l.getLast hne
    have hl_eq : l = p ++ [s] := (List.dropLast_append_getLast hne).symm
    rw [hl_eq] at hl
    rcases perm_unbump_init p hl with ⟨hs, hp⟩
    refine ⟨s, hs, p.map (unbump s), hp, ?_⟩
    have hne_s : ∀ y ∈ p, y ≠ s := by
      have hnd := hl.nodup_iff.mpr List.nodup_range
      rw [List.nodup_append] at hnd
      intro y hy hys; exact hnd.2.2 y hy s (by simp) hys
    have hback : (p.map (unbump s)).map (bump s) = p := by
      rw [List.map_map]
      have : p.map (bump s ∘ unbump s) = p.map id :=
        List.map_congr_left fun y hy => bump_unbump s y (hne_s y hy)
      simpa using this
    rw [hback, hl_eq]
  · rintro ⟨s, hs, q, hq, rfl⟩
    exact perm_map_bump_append hs q hq

private lemma list_filter_length_sum {α : Type*} (L : List α) (f : α → ℕ)
    (P : ℕ → Prop) [DecidablePred P] (S : List ℕ) (hnd : S.Nodup)
    (hmem : ∀ x ∈ L, P (f x) ↔ f x ∈ S) :
    (L.filter (fun x => decide (P (f x)))).length =
      (S.map (fun r => (L.filter (fun x => decide (f x = r))).length)).sum := by
  have h1 : L.filter (fun x => decide (P (f x))) = L.filter (fun x => decide (f x ∈ S)) := by
    apply List.filter_congr; intro x hx; simp [hmem x hx]
  rw [h1]
  have hgen : ∀ T : List ℕ, T.Nodup →
      (L.filter (fun x => decide (f x ∈ T))).length =
        (T.map (fun r => (L.filter (fun x => decide (f x = r))).length)).sum := by
    intro T hT
    induction T with
    | nil => simp
    | cons a as ih =>
      rw [List.nodup_cons] at hT
      have hadd : ∀ (M : List α) (p1 p2 : α → Bool),
          (∀ x, ¬ (p1 x = true ∧ p2 x = true)) →
          (M.filter (fun x => p1 x || p2 x)).length = (M.filter p1).length + (M.filter p2).length := by
        intro M p1 p2 hd
        induction M with
        | nil => simp
        | cons x xs ihM =>
          simp only [List.filter_cons]
          cases hp1 : p1 x <;> cases hp2 : p2 x
          · simp [ihM]
          · simp [ihM]; omega
          · simp [ihM]; omega
          · exact absurd ⟨hp1, hp2⟩ (hd x)
      rw [List.map_cons, List.sum_cons, ← ih hT.2, ← hadd L (fun x => decide (f x = a)) (fun x => decide (f x ∈ as)) (by
        intro x ⟨h1, h2⟩
        simp only [decide_eq_true_eq] at h1 h2
        exact hT.1 (h1 ▸ h2))]
      congr 1; apply List.filter_congr; intro x _
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
        List.mem_cons]
  exact hgen S hnd

private lemma range_filter_lt (k s : ℕ) :
    (List.range k).filter (fun r => decide (r < s)) = (List.range k).take s := by
  have haux : ∀ k, (List.range k).filter (fun r => decide (r < s)) = List.range (min s k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.filter_append, ih]
      by_cases hks : k < s
      · rw [List.filter_cons_of_pos (by simp [hks]), List.filter_nil]
        rw [show min s (k + 1) = k + 1 by omega, show min s k = k by omega, List.range_succ]
      · rw [List.filter_cons_of_neg (by simp [hks]), List.filter_nil, List.append_nil]
        rw [show min s (k + 1) = s by omega, show min s k = s by omega]
  rw [haux]
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2; simp

private lemma range_filter_ge (k s : ℕ) :
    (List.range k).filter (fun r => decide (s ≤ r)) = (List.range k).drop s := by
  have haux : (List.range k).filter (fun r => decide (s ≤ r)) =
      (List.range (k - s)).map (s + ·) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.filter_append, ih]
      by_cases hsk : s ≤ k
      · rw [List.filter_cons_of_pos (by simp [hsk]), List.filter_nil]
        rw [show k + 1 - s = (k - s) + 1 by omega, List.range_succ, List.map_append,
          List.map_singleton, show s + (k - s) = k by omega]
      · rw [List.filter_cons_of_neg (by simp [hsk]), List.filter_nil, List.append_nil]
        rw [show k + 1 - s = 0 by omega, show k - s = 0 by omega]
  rw [haux]
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2; simp

private def countML (n m r : ℕ) : ℕ :=
  ((List.range n).permutations'.filter (fun l =>
    decide (descMaskFrom 0 l = m ∧ l.getD (n - 1) 0 = r))).length

private lemma countML_step (k : ℕ) (hk : 1 ≤ k) (m s : ℕ) (hm : m < 2 ^ k) (hs : s < k + 1) :
    countML (k + 1) m s =
      if m < 2 ^ (k - 1) then
        (((List.range k).take s).map (fun r => countML k m r)).sum
      else
        (((List.range k).drop s).map (fun r => countML k (m - 2 ^ (k - 1)) r)).sum := by
  unfold countML
  have hp := (perm_expand_last k).filter (fun l =>
    decide (descMaskFrom 0 l = m ∧ l.getD k 0 = s))
  rw [Nat.add_sub_cancel, hp.length_eq, List.filter_flatMap, List.length_flatMap]
  have hterm : ∀ t ∈ List.range (k + 1),
      (((List.range k).permutations'.map (fun q => q.map (bump t) ++ [t])).filter
        (fun l => decide (descMaskFrom 0 l = m ∧ l.getD k 0 = s))).length =
      if t = s then
        ((List.range k).permutations'.filter (fun q =>
          decide (descMaskFrom 0 q + (if s ≤ q.getD (k - 1) 0 then 2 ^ (k - 1) else 0) = m))).length
      else 0 := by
    intro t _
    rw [List.filter_map, List.length_map]
    by_cases hts : t = s
    · subst hts; simp only [ite_true]
      congr 1; apply List.filter_congr
      intro q hq
      have hlen : q.length = k := by
        rw [(List.mem_permutations'.mp hq).length_eq, List.length_range]
      have hne : q.map (bump t) ≠ [] := by
        intro h; have := congrArg List.length h; simp [hlen] at this; omega
      have hgetk : (q.map (bump t) ++ [t]).getD k 0 = t := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hlen])]
        simp [hlen]
      have hmask : descMaskFrom 0 (q.map (bump t) ++ [t]) =
          descMaskFrom 0 q + (if t ≤ q.getD (k - 1) 0 then 2 ^ (k - 1) else 0) := by
        rw [descMaskFrom_append_singleton 0 _ t hne, descMaskFrom_map_bump, List.length_map, hlen,
          zero_add]
        have hidx : k - 1 < q.length := by omega
        have hget : (q.map (bump t)).getD (k - 1) 0 = bump t (q.getD (k - 1) 0) := by
          simp [List.getD_eq_getElem?_getD, hidx]
        rw [hget]
        have hiff : t < bump t (q.getD (k - 1) 0) ↔ t ≤ q.getD (k - 1) 0 := by
          unfold bump; split_ifs <;> omega
        rw [if_congr hiff rfl rfl]
      simp only [Function.comp_apply, hgetk, hmask, and_true]
    · simp only [if_neg hts]
      apply List.length_eq_zero_iff.mpr
      apply List.filter_eq_nil_iff.mpr
      intro q hq
      have hlen : q.length = k := by
        rw [(List.mem_permutations'.mp hq).length_eq, List.length_range]
      have hgetk : (q.map (bump t) ++ [t]).getD k 0 = t := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hlen])]
        simp [hlen]
      simp only [Function.comp_apply, hgetk, decide_eq_true_eq, not_and]
      intro _ heq; exact hts heq
  rw [List.map_congr_left hterm]
  have hsingle : ((List.range (k + 1)).map (fun t =>
      if t = s then
        ((List.range k).permutations'.filter (fun q =>
          decide (descMaskFrom 0 q + (if s ≤ q.getD (k - 1) 0 then 2 ^ (k - 1) else 0) = m))).length
      else 0)).sum =
      ((List.range k).permutations'.filter (fun q =>
        decide (descMaskFrom 0 q + (if s ≤ q.getD (k - 1) 0 then 2 ^ (k - 1) else 0) = m))).length := by
    have : ∀ (L : List ℕ) (v : ℕ), L.Nodup → s ∈ L →
        (L.map (fun t => if t = s then v else 0)).sum = v := by
      intro L v hnd hmem
      induction L with
      | nil => simp at hmem
      | cons a as ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons]
        by_cases has : a = s
        · subst has; simp only [ite_true]
          have : as.map (fun t => if t = a then v else 0) = as.map (fun _ => 0) :=
            List.map_congr_left fun t ht => if_neg (fun heq => by subst heq; exact hnd.1 ht)
          rw [this]; simp
        · simp only [if_neg has, zero_add]
          exact ih hnd.2 (by simpa [Ne.symm has] using hmem)
    exact this _ _ List.nodup_range (List.mem_range.mpr hs)
  rw [hsingle]
  have hq_lt : ∀ q ∈ (List.range k).permutations', q.getD (k - 1) 0 < k := by
    intro q hq
    have hperm := List.mem_permutations'.mp hq
    have hlen : q.length = k := by rw [hperm.length_eq, List.length_range]
    have hidx : k - 1 < q.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    exact List.mem_range.mp (hperm.subset (List.getElem_mem hidx))
  have hfilt_eq : ∀ (m' : ℕ) (P : ℕ → Prop) [DecidablePred P],
      ((List.range k).permutations'.filter (fun q =>
        decide (descMaskFrom 0 q = m' ∧ P (q.getD (k - 1) 0)))).length =
      (((List.range k).filter (fun r => decide (P r))).map (fun r =>
        ((List.range k).permutations'.filter (fun q =>
          decide (descMaskFrom 0 q = m' ∧ q.getD (k - 1) 0 = r))).length)).sum := by
    intro m' P _
    have hsub := list_filter_length_sum
      ((List.range k).permutations'.filter (fun q => decide (descMaskFrom 0 q = m')))
      (fun q => q.getD (k - 1) 0) P
      ((List.range k).filter (fun r => decide (P r)))
      (List.nodup_range.filter _)
      (fun q hq => by
        have hq' := (List.mem_filter.mp hq).1
        constructor
        · intro hp; exact List.mem_filter.mpr ⟨List.mem_range.mpr (hq_lt q hq'), decide_eq_true hp⟩
        · intro hm; exact of_decide_eq_true (List.mem_filter.mp hm).2)
    have hLHS : ((List.range k).permutations'.filter (fun q => decide (descMaskFrom 0 q = m'))).filter
        (fun q => decide (P (q.getD (k - 1) 0))) =
      (List.range k).permutations'.filter (fun q =>
        decide (descMaskFrom 0 q = m' ∧ P (q.getD (k - 1) 0))) := by
      rw [List.filter_filter]; apply List.filter_congr; intro q _
      by_cases h1 : descMaskFrom 0 q = m' <;> by_cases h2 : P (q.getD (k - 1) 0) <;> simp [h1, h2]
    rw [← hLHS, hsub]
    congr 1; apply List.map_congr_left; intro r _
    rw [List.filter_filter]; congr 1; apply List.filter_congr; intro q _
    by_cases h1 : descMaskFrom 0 q = m' <;> by_cases h2 : q.getD (k - 1) 0 = r <;> simp [h1, h2]
  by_cases hm' : m < 2 ^ (k - 1)
  · rw [if_pos hm']
    have heq : (List.range k).permutations'.filter (fun q =>
        decide (descMaskFrom 0 q + (if s ≤ q.getD (k - 1) 0 then 2 ^ (k - 1) else 0) = m)) =
      (List.range k).permutations'.filter (fun q =>
        decide (descMaskFrom 0 q = m ∧ q.getD (k - 1) 0 < s)) := by
      apply List.filter_congr; intro q hq
      have hlen : q.length = k := by
        rw [(List.mem_permutations'.mp hq).length_eq, List.length_range]
      have hd : descMaskFrom 0 q < 2 ^ (k - 1) := by
        have := descMaskFrom_lt 0 q; rwa [hlen, zero_add] at this
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      by_cases hsr : s ≤ q.getD (k - 1) 0
      · rw [if_pos hsr]; constructor <;> intro h <;> omega
      · rw [if_neg hsr]; exact ⟨fun h => ⟨by omega, by omega⟩, fun ⟨h, _⟩ => by omega⟩
    rw [heq, hfilt_eq m (· < s), range_filter_lt]
  · rw [if_neg hm']
    have heq : (List.range k).permutations'.filter (fun q =>
        decide (descMaskFrom 0 q + (if s ≤ q.getD (k - 1) 0 then 2 ^ (k - 1) else 0) = m)) =
      (List.range k).permutations'.filter (fun q =>
        decide (descMaskFrom 0 q = m - 2 ^ (k - 1) ∧ s ≤ q.getD (k - 1) 0)) := by
      apply List.filter_congr; intro q hq
      have hlen : q.length = k := by
        rw [(List.mem_permutations'.mp hq).length_eq, List.length_range]
      have hd : descMaskFrom 0 q < 2 ^ (k - 1) := by
        have := descMaskFrom_lt 0 q; rwa [hlen, zero_add] at this
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      by_cases hsr : s ≤ q.getD (k - 1) 0
      · rw [if_pos hsr]; simp only [hsr, and_true]; omega
      · rw [if_neg hsr]; constructor <;> intro h <;> omega
    rw [heq, hfilt_eq (m - 2 ^ (k - 1)) (s ≤ ·), range_filter_ge]

private def dpNext (k : ℕ) (prev : List (List ℕ)) : List (List ℕ) :=
  prev.map (fun row => (List.range (k + 1)).map (fun s => (row.take s).sum)) ++
  prev.map (fun row => (List.range (k + 1)).map (fun s => (row.drop s).sum))

private def dpTab : ℕ → List (List ℕ)
  | 0 => []
  | 1 => [[1]]
  | k + 2 => dpNext (k + 1) (dpTab (k + 1))

private lemma dpTab_shape (n : ℕ) (hn : 1 ≤ n) :
    (dpTab n).length = 2 ^ (n - 1) ∧ ∀ row ∈ dpTab n, row.length = n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [dpTab]
    | succ k =>
      rcases ih (by omega) with ⟨hlen, hrows⟩
      simp only [dpTab, dpNext, List.length_append, List.length_map, List.mem_append, List.mem_map]
      constructor
      · rw [hlen]; simp only [Nat.add_sub_cancel]; rw [pow_succ]; omega
      · intro row hrow
        rcases hrow with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp

private lemma dpTab_spec (n : ℕ) (hn : 1 ≤ n) (m r : ℕ) (hm : m < 2 ^ (n - 1)) (hr : r < n) :
    ((dpTab n).getD m []).getD r 0 = countML n m r := by
  induction n generalizing m r with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hm0 : m = 0 := by omega
      have hr0 : r = 0 := by omega
      subst hm0 hr0
      decide
    | succ k =>
      let k' := k + 1
      have hsh := dpTab_shape k' (by omega)
      have hpow : 2 ^ (k' - 1) = 2 ^ k := by simp [k']
      have hm' : m < 2 ^ k' := by simpa [k'] using hm
      rw [countML_step k' (by omega) m r hm' hr]
      have hrow_sum : ∀ (row : List ℕ) (f : ℕ → ℕ), row.length = k' →
          (∀ j < k', row.getD j 0 = f j) →
          (row.take r).sum = (((List.range k').take r).map f).sum ∧
          (row.drop r).sum = (((List.range k').drop r).map f).sum := by
        intro row f hrl hrf
        constructor
        · congr 1; apply List.ext_getElem
          · simp [hrl]
          · intro i hi1 hi2
            simp only [List.getElem_take, List.getElem_map, List.getElem_range]
            have hi' : i < k' := by simp [hrl] at hi1; omega
            simpa [List.getD_eq_getElem?_getD, hrl, hi'] using hrf i hi'
        · congr 1; apply List.ext_getElem
          · simp [hrl]
          · intro i hi1 hi2
            simp only [List.getElem_drop, List.getElem_map, List.getElem_range]
            have hi' : r + i < k' := by simp [hrl] at hi1; omega
            simpa [List.getD_eq_getElem?_getD, hrl, hi'] using hrf (r + i) hi'
      simp only [dpTab, dpNext]
      by_cases hmlt : m < 2 ^ (k' - 1)
      · rw [if_pos hmlt]
        have hlen_l : ((dpTab k').map (fun row =>
            (List.range (k' + 1)).map (fun s => (row.take s).sum))).length = 2 ^ (k' - 1) := by
          simp [hsh.1]
        have hget : ((dpTab k').map (fun row => (List.range (k' + 1)).map (fun s => (row.take s).sum)) ++
            (dpTab k').map (fun row => (List.range (k' + 1)).map (fun s => (row.drop s).sum))).getD m [] =
            (List.range (k' + 1)).map (fun s => (((dpTab k').getD m []).take s).sum) := by
          rw [List.getD_append _ _ _ _ (by omega)]
          simp [List.getD_eq_getElem?_getD, hsh.1, hmlt]
        rw [hget]
        have hgetr : ((List.range (k' + 1)).map (fun s => (((dpTab k').getD m []).take s).sum)).getD r 0 =
            (((dpTab k').getD m []).take r).sum := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hr)]
          simp
        rw [hgetr]
        have hrl : ((dpTab k').getD m []).length = k' :=
          hsh.2 _ (by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
            exact List.getElem_mem (by omega))
        exact (hrow_sum _ _ hrl (fun j hj => ih (by omega) m j hmlt hj)).1
      · rw [if_neg hmlt]
        have hsub : m - 2 ^ (k' - 1) < 2 ^ (k' - 1) := by
          have hm_lt : m < 2 ^ (k + 1) := hm'
          rw [pow_succ] at hm_lt
          change m - 2 ^ k < 2 ^ k
          omega
        have hlen_l : ((dpTab k').map (fun row =>
            (List.range (k' + 1)).map (fun s => (row.take s).sum))).length = 2 ^ (k' - 1) := by
          simp [hsh.1]
        have hget : ((dpTab k').map (fun row => (List.range (k' + 1)).map (fun s => (row.take s).sum)) ++
            (dpTab k').map (fun row => (List.range (k' + 1)).map (fun s => (row.drop s).sum))).getD m [] =
            (List.range (k' + 1)).map (fun s => (((dpTab k').getD (m - 2 ^ (k' - 1)) []).drop s).sum) := by
          rw [List.getD_append_right _ _ _ _ (by omega), hlen_l]
          simp [List.getD_eq_getElem?_getD, hsh.1, hsub]
        rw [hget]
        have hgetr : ((List.range (k' + 1)).map (fun s =>
            (((dpTab k').getD (m - 2 ^ (k' - 1)) []).drop s).sum)).getD r 0 =
            (((dpTab k').getD (m - 2 ^ (k' - 1)) []).drop r).sum := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hr)]
          simp
        rw [hgetr]
        have hrl : ((dpTab k').getD (m - 2 ^ (k' - 1)) []).length = k' :=
          hsh.2 _ (by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
            exact List.getElem_mem (by omega))
        exact (hrow_sum _ _ hrl (fun j hj => ih (by omega) (m - 2 ^ (k' - 1)) j hsub hj)).2

private lemma beta_eq_dpSum (n m : ℕ) (hn : 1 ≤ n) (hm : m < 2 ^ (n - 1)) :
    beta n ((Finset.Icc 1 (n - 1)).filter (fun i => m.testBit (i - 1))) =
      ((dpTab n).map List.sum).getD m 0 := by
  rw [beta_eq_maskCount n m hm]
  have hsh := dpTab_shape n hn
  have hq_lt : ∀ q ∈ (List.range n).permutations', q.getD (n - 1) 0 < n := by
    intro q hq
    have hperm := List.mem_permutations'.mp hq
    have hlen : q.length = n := by rw [hperm.length_eq, List.length_range]
    have hidx : n - 1 < q.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    exact List.mem_range.mp (hperm.subset (List.getElem_mem hidx))
  have hsum := list_filter_length_sum
    ((List.range n).permutations'.filter (fun l => decide (descMaskFrom 0 l = m)))
    (fun l => l.getD (n - 1) 0) (fun _ => True) (List.range n) List.nodup_range
    (fun l hl => by
      simp only [List.mem_range, true_iff]
      exact hq_lt l (List.mem_filter.mp hl).1)
  have hLHS : ((List.range n).permutations'.filter (fun l => decide (descMaskFrom 0 l = m))).filter
      (fun _ => decide True) =
      (List.range n).permutations'.filter (fun l => decide (descMaskFrom 0 l = m)) := by
    simp
  rw [← hLHS, hsum]
  have hRHS : ((dpTab n).map List.sum).getD m 0 = ((dpTab n).getD m []).sum := by
    simp [List.getD_eq_getElem?_getD, hsh.1, hm]
  rw [hRHS]
  have hrl : ((dpTab n).getD m []).length = n :=
    hsh.2 _ (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem (by omega))
  have hrow_eq : ((dpTab n).getD m []).sum =
      ((List.range n).map (fun r => ((dpTab n).getD m []).getD r 0)).sum := by
    congr 1; apply List.ext_getElem
    · rw [List.length_map, List.length_range, hrl]
    · intro i hi1 hi2
      rw [List.getElem_map, List.getElem_range]
      exact (List.getD_eq_getElem ((dpTab n).getD m []) 0 hi1).symm
  rw [hrow_eq]; congr 1; apply List.map_congr_left
  intro r hr
  have hr' : r < n := List.mem_range.mp hr
  rw [dpTab_spec n hn m r hm hr', countML, List.filter_filter]
  congr 1; apply List.filter_congr; intro l _
  by_cases h1 : descMaskFrom 0 l = m <;> by_cases h2 : l.getD (n - 1) 0 = r <;> simp [h1, h2]

private lemma testBit_sum_two_pow (T : Finset ℕ) (k : ℕ) :
    (∑ i ∈ T, 2 ^ i).testBit k = decide (k ∈ T) := by
  induction T using Finset.induction_on generalizing k with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.sum_insert ha]
    have hno : ∀ j : ℕ, (2 ^ a).testBit j = false ∨ (∑ i ∈ T, 2 ^ i).testBit j = false := by
      intro j
      by_cases hj : j = a
      · subst hj; right; rw [ih j]; simp [ha]
      · left; rw [Nat.testBit_two_pow]; simp [Ne.symm hj]
    have hadd_bit : ∀ x y : ℕ, (∀ j, x.testBit j = false ∨ y.testBit j = false) →
        (x + y).testBit k = (x.testBit k).xor (y.testBit k) := by
      intro x y
      induction x using Nat.strong_induction_on generalizing y k with
      | _ x ihx =>
        by_cases hx0 : x = 0
        · subst hx0; intro _; simp
        · intro hdisj
          have h0 : x % 2 = 0 ∨ y % 2 = 0 := by
            have := hdisj 0
            simp only [Nat.testBit_zero, decide_eq_false_iff_not] at this
            omega
          have hsub : ∀ j, (x / 2).testBit j = false ∨ (y / 2).testBit j = false := fun j => by
            simpa [Nat.testBit_div_two] using hdisj (j + 1)
          cases k with
          | zero =>
            simp only [Nat.testBit_zero]
            rcases h0 with h | h
            · have hx2 := Nat.mod_lt x (by omega : 0 < 2)
              have hy2 := Nat.mod_lt y (by omega : 0 < 2)
              rw [Nat.add_mod, h]; simp [Bool.xor]
            · have hx2 := Nat.mod_lt x (by omega : 0 < 2)
              have hy2 := Nat.mod_lt y (by omega : 0 < 2)
              rw [Nat.add_mod, h]; simp [Bool.xor]
          | succ k =>
            have hdiv : (x + y) / 2 = x / 2 + y / 2 := by
              rcases h0 with h | h <;> omega
            rw [Nat.testBit_succ, hdiv, Nat.testBit_succ, Nat.testBit_succ]
            exact ihx (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx0) (by omega)) k (y / 2) hsub
    rw [hadd_bit _ _ hno, Nat.testBit_two_pow, ih k]
    by_cases hka : a = k
    · subst hka; simp [ha]
    · simp [hka, Ne.symm hka]

private lemma dp_le_check (n oddM evenM : ℕ) (hn : 1 ≤ n)
    (hodd_lt : oddM < 2 ^ (n - 1)) (heven_lt : evenM < 2 ^ (n - 1))
    (hodd : (Finset.Icc 1 (n - 1)).filter Odd =
      (Finset.Icc 1 (n - 1)).filter (fun i => oddM.testBit (i - 1)))
    (heven : (Finset.Icc 1 (n - 1)).filter Even =
      (Finset.Icc 1 (n - 1)).filter (fun i => evenM.testBit (i - 1)))
    (hall : ((dpTab n).map List.sum).all (fun c =>
      decide (c ≤ ((dpTab n).map List.sum).getD oddM 0 ∧
        c ≤ ((dpTab n).map List.sum).getD evenM 0)) = true)
    (S : Finset ℕ) (hS : S ∈ (Finset.Icc 1 (n - 1)).powerset) :
    beta n S ≤ beta n ((Finset.Icc 1 (n - 1)).filter Odd) ∧
      beta n S ≤ beta n ((Finset.Icc 1 (n - 1)).filter Even) := by
  let T : Finset ℕ := S.image (· - 1)
  let m : ℕ := ∑ j ∈ T, 2 ^ j
  have hSsub : ∀ x ∈ S, 1 ≤ x ∧ x ≤ n - 1 := fun x hx =>
    Finset.mem_Icc.mp (Finset.mem_powerset.mp hS hx)
  have hm_lt : m < 2 ^ (n - 1) := by
    have hsub : T ⊆ Finset.range (n - 1) := by
      intro j hj; rcases Finset.mem_image.mp hj with ⟨x, hx, rfl⟩
      have := hSsub x hx; exact Finset.mem_range.mpr (by omega)
    have hle : m ≤ ∑ j ∈ Finset.range (n - 1), 2 ^ j := Finset.sum_le_sum_of_subset hsub
    have hgeom : ∀ r, ∑ j ∈ Finset.range r, 2 ^ j = 2 ^ r - 1 := by
      intro r; induction r with
      | zero => simp
      | succ r ih => rw [Finset.sum_range_succ, ih, pow_succ]; have := Nat.two_pow_pos r; omega
    have := hgeom (n - 1); have := Nat.two_pow_pos (n - 1); omega
  have hS_eq : S = (Finset.Icc 1 (n - 1)).filter (fun i => m.testBit (i - 1)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc, m, testBit_sum_two_pow, decide_eq_true_eq]
    constructor
    · intro hx; exact ⟨hSsub x hx, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
    · rintro ⟨hx, hmem⟩
      rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
      have := hSsub y hy
      have : y = x := by omega
      rwa [← this]
  rw [hS_eq, hodd, heven, beta_eq_dpSum n m hn hm_lt,
    beta_eq_dpSum n oddM hn hodd_lt, beta_eq_dpSum n evenM hn heven_lt]
  have hlen : ((dpTab n).map List.sum).length = 2 ^ (n - 1) := by
    rw [List.length_map, (dpTab_shape n hn).1]
  rw [List.all_eq_true] at hall
  have hmem : ((dpTab n).map List.sum).getD m 0 ∈ (dpTab n).map List.sum := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem (by omega)
  exact of_decide_eq_true (hall _ hmem)

theorem OMA.solution : type_of% @OMA.S_mo_448180.main := by
  intro n hn S hS
  rw [Finset.mem_Icc] at hn
  rcases hn with ⟨hn1, hn6⟩
  interval_cases n
  · exact dp_le_check 1 0 0 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) S hS
  · exact dp_le_check 2 1 0 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) S hS
  · exact dp_le_check 3 1 2 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) S hS
  · exact dp_le_check 4 5 2 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) S hS
  · exact dp_le_check 5 5 10 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) S hS
  · exact dp_le_check 6 21 10 (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) S hS

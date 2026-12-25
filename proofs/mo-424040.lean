import OMAStatements.S_mo_424040
import Mathlib

namespace Mo424040Aux

open OMA.S_mo_424040

def interleave : List ℕ → List ℕ → List ℕ
  | x :: xs, y :: ys => x :: y :: interleave xs ys
  | xs, [] => xs
  | [], ys => ys

def splitOdd : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: _ :: rest => x :: splitOdd rest

def splitEven : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | _ :: y :: rest => y :: splitEven rest

private theorem interleave_split (l : List ℕ) : interleave (splitOdd l) (splitEven l) = l := by
  induction l using splitOdd.induct with
  | case1 => rfl
  | case2 x => rfl
  | case3 x y rest ih => simp [splitOdd, splitEven, interleave, ih]

private theorem splitOdd_interleave (xs ys : List ℕ)
    (hl : xs.length = ys.length ∨ xs.length = ys.length + 1) :
    splitOdd (interleave xs ys) = xs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons x xs' ih =>
    cases ys with
    | nil =>
      cases xs' with
      | nil => rfl
      | cons _ _ => simp at hl
    | cons y ys' =>
      have hl' : xs'.length = ys'.length ∨ xs'.length = ys'.length + 1 := by simp at hl; omega
      simp [interleave, splitOdd, ih ys' hl']

private theorem splitEven_interleave (xs ys : List ℕ)
    (hl : xs.length = ys.length ∨ xs.length = ys.length + 1) :
    splitEven (interleave xs ys) = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hl
  | cons x xs' ih =>
    cases ys with
    | nil =>
      cases xs' with
      | nil => rfl
      | cons _ _ => simp at hl
    | cons y ys' =>
      have hl' : xs'.length = ys'.length ∨ xs'.length = ys'.length + 1 := by simp at hl; omega
      simp [interleave, splitEven, ih ys' hl']

private theorem perm_interleave (xs ys : List ℕ) : (interleave xs ys).Perm (xs ++ ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [interleave]
  | cons x xs' ih =>
    cases ys with
    | nil => simp [interleave]
    | cons y ys' =>
      have h1 : (interleave xs' ys').Perm (xs' ++ ys') := ih ys'
      have h2 : (x :: y :: interleave xs' ys').Perm (x :: y :: (xs' ++ ys')) := (h1.cons y).cons x
      have h3 : (y :: (xs' ++ ys')).Perm (xs' ++ y :: ys') := List.perm_middle.symm
      exact h2.trans (h3.cons x)

private theorem mem_insertEverywhere {x : ℕ} {xs l : List ℕ} :
    l ∈ insertEverywhere x xs → l.Perm (x :: xs) := by
  induction xs generalizing l with
  | nil => intro h; simp [insertEverywhere] at h; rw [h]
  | cons a as ih =>
    intro h; simp [insertEverywhere] at h
    rcases h with rfl | ⟨t, ht, rfl⟩
    · exact List.Perm.refl _
    · exact ((ih ht).cons a).trans (List.Perm.swap x a as)

private theorem perm_of_mem_perms {xs l : List ℕ} : l ∈ perms xs → l.Perm xs := by
  induction xs generalizing l with
  | nil => intro h; simp [perms] at h; rw [h]
  | cons x xs ih =>
    intro h; simp [perms] at h
    obtain ⟨t, ht, hl⟩ := h
    exact (mem_insertEverywhere hl).trans ((ih ht).cons x)

private theorem insertEverywhere_nodup_mem {x : ℕ} {xs : List ℕ} (hx : x ∉ xs) (hn : xs.Nodup) :
    (insertEverywhere x xs).Nodup := by
  induction xs with
  | nil => simp [insertEverywhere]
  | cons a as ih =>
    have hx' : x ≠ a ∧ x ∉ as := by simpa using hx
    have hn' : a ∉ as ∧ as.Nodup := List.nodup_cons.mp hn
    simp only [insertEverywhere, List.nodup_cons, List.mem_map, not_exists, not_and]
    refine ⟨fun t _ hEq => hx'.1 (by cases hEq; rfl),
      (ih hx'.2 hn'.2).map fun _ _ h => (List.cons.inj h).2⟩

private theorem insertEverywhere_disjoint {x : ℕ} {xs ys : List ℕ}
    (hxs : x ∉ xs) (hys : x ∉ ys) (hne : xs ≠ ys) :
    ∀ l, l ∈ insertEverywhere x xs → l ∉ insertEverywhere x ys := by
  induction xs generalizing ys with
  | nil =>
    intro l hl hly
    simp [insertEverywhere] at hl; subst hl
    have := (mem_insertEverywhere hly).length_eq
    simp at this
    cases ys <;> simp_all
  | cons a as ih =>
    cases ys with
    | nil =>
      intro l hl hly
      simp [insertEverywhere] at hly; subst hly
      have := (mem_insertEverywhere hl).length_eq
      simp at this
    | cons b bs =>
      have hx1 : x ≠ a ∧ x ∉ as := by simpa using hxs
      have hx2 : x ≠ b ∧ x ∉ bs := by simpa using hys
      intro l hl hly
      simp [insertEverywhere] at hl hly
      rcases hl with rfl | ⟨t, ht, rfl⟩
      · rcases hly with hEq | ⟨u, _, hEq⟩
        · exact hne (by cases hEq; rfl)
        · cases hEq; exact hx2.1 rfl
      · rcases hly with hEq | ⟨u, hu, hEq⟩
        · cases hEq; exact hx1.1 rfl
        · cases hEq; exact ih hx1.2 hx2.2 (fun h => hne (by rw [h])) t ht hu

private theorem perms_nodup {xs : List ℕ} (hn : xs.Nodup) : (perms xs).Nodup := by
  induction xs with
  | nil => simp [perms]
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := List.nodup_cons.mp hn
    simp only [perms, List.nodup_flatMap]
    refine ⟨fun t ht => insertEverywhere_nodup_mem
        (fun h => hx ((perm_of_mem_perms ht).subset h))
        ((perm_of_mem_perms ht).nodup_iff.mpr hxs),
      (ih hxs).imp_of_mem fun {t1 t2} ht1 ht2 hne =>
        List.disjoint_left.mpr fun l hl1 hl2 =>
          insertEverywhere_disjoint
            (fun h => hx ((perm_of_mem_perms ht1).subset h))
            (fun h => hx ((perm_of_mem_perms ht2).subset h))
            hne l hl1 hl2⟩

private theorem mem_insertEverywhere_of_split {x : ℕ} (xs ys : List ℕ) :
    xs ++ x :: ys ∈ insertEverywhere x (xs ++ ys) := by
  induction xs with
  | nil =>
    cases ys <;> simp [insertEverywhere]
  | cons a as ih =>
    simp only [List.cons_append, insertEverywhere, List.mem_cons, List.mem_map]
    exact Or.inr ⟨as ++ x :: ys, ih, rfl⟩

private theorem mem_perms_of_perm {xs l : List ℕ} (h : l.Perm xs) : l ∈ perms xs := by
  induction xs generalizing l with
  | nil => simp [perms]; exact h.eq_nil
  | cons x xs ih =>
    have hx : x ∈ l := h.symm.subset (List.mem_cons_self ..)
    obtain ⟨ys, zs, rfl⟩ := List.append_of_mem hx
    have hrest : (ys ++ zs).Perm xs :=
      (List.perm_cons x).mp (List.perm_middle.symm.trans h)
    simp only [perms, List.mem_flatMap]
    exact ⟨ys ++ zs, ih hrest, mem_insertEverywhere_of_split ys zs⟩

private theorem mem_perms_iff {xs l : List ℕ} : l ∈ perms xs ↔ l.Perm xs :=
  ⟨perm_of_mem_perms, mem_perms_of_perm⟩

private theorem filter_splitOdd_eq (l : List ℕ) (hp : ParityAlt l = true) :
    l.filter (fun x => x % 2 == 1) = splitOdd l := by
  induction l using splitOdd.induct with
  | case1 => rfl
  | case2 x =>
    have h0 : x % 2 = 1 := by simpa [List.getD] using (List.all_eq_true.mp hp) 0 (by simp)
    simp [splitOdd, h0]
  | case3 x y rest ih =>
    have h0 : x % 2 = 1 := by simpa [List.getD] using (List.all_eq_true.mp hp) 0 (by simp)
    have h1 : y % 2 = 0 := by simpa [List.getD] using (List.all_eq_true.mp hp) 1 (by simp)
    have hr : ParityAlt rest = true := by
      apply List.all_eq_true.mpr
      intro k hk
      have := (List.all_eq_true.mp hp) (k + 2) (by simp at hk ⊢; omega)
      simpa [List.getD, show (k + 2 + 1) % 2 = (k + 1) % 2 by omega] using this
    simp [splitOdd, h0, h1, ih hr]

private theorem filter_splitEven_eq (l : List ℕ) (hp : ParityAlt l = true) :
    l.filter (fun x => x % 2 == 0) = splitEven l := by
  induction l using splitOdd.induct with
  | case1 => rfl
  | case2 x =>
    have h0 : x % 2 = 1 := by simpa [List.getD] using (List.all_eq_true.mp hp) 0 (by simp)
    simp [splitEven, h0]
  | case3 x y rest ih =>
    have h0 : x % 2 = 1 := by simpa [List.getD] using (List.all_eq_true.mp hp) 0 (by simp)
    have h1 : y % 2 = 0 := by simpa [List.getD] using (List.all_eq_true.mp hp) 1 (by simp)
    have hr : ParityAlt rest = true := by
      apply List.all_eq_true.mpr
      intro k hk
      have := (List.all_eq_true.mp hp) (k + 2) (by simp at hk ⊢; omega)
      simpa [List.getD, show (k + 2 + 1) % 2 = (k + 1) % 2 by omega] using this
    simp [splitEven, h0, h1, ih hr]

private theorem parityAlt_interleave (xs ys : List ℕ)
    (hodd : ∀ x ∈ xs, x % 2 = 1) (heven : ∀ y ∈ ys, y % 2 = 0)
    (hlen : xs.length = ys.length ∨ xs.length = ys.length + 1) :
    ParityAlt (interleave xs ys) = true := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [interleave, ParityAlt]
    | cons _ _ => simp at hlen
  | cons x xs' ih =>
    cases ys with
    | nil =>
      cases xs' with
      | nil =>
        have hx := hodd x (List.mem_cons_self ..)
        simp only [interleave, ParityAlt, List.all_eq_true, List.mem_range, List.length_singleton,
          beq_iff_eq]
        intro k hk
        have hk0 : k = 0 := by omega
        subst hk0; simpa [List.getD] using hx
      | cons _ _ => simp at hlen
    | cons y ys' =>
      have hx := hodd x (List.mem_cons_self ..)
      have hy := heven y (List.mem_cons_self ..)
      have hlen' : xs'.length = ys'.length ∨ xs'.length = ys'.length + 1 := by
        simp at hlen; omega
      have hr := ih ys'
        (fun a ha => hodd a (List.mem_cons_of_mem x ha))
        (fun b hb => heven b (List.mem_cons_of_mem y hb)) hlen'
      simp only [ParityAlt, interleave, List.all_eq_true, List.mem_range, beq_iff_eq] at hr ⊢
      intro k hk
      cases k with
      | zero => simpa [List.getD] using hx
      | succ k' =>
        cases k' with
        | zero => simpa [List.getD] using hy
        | succ k'' =>
          have hk'' : k'' < (interleave xs' ys').length := by
            simp only [List.length_cons] at hk; omega
          have := hr k'' hk''
          have hmod : (k'' + 1 + 1 + 1) % 2 = (k'' + 1) % 2 := by omega
          simpa [List.getD, hmod] using this

def avoids321FastAux (maxSeen nonMax : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs =>
    if x < nonMax then false
    else if maxSeen < x then avoids321FastAux x nonMax xs
    else avoids321FastAux maxSeen x xs

def avoids321Fast (l : List ℕ) : Bool := avoids321FastAux 0 0 l

private theorem avoids321FastAux_iff (pre suf : List ℕ) (maxSeen nonMax : ℕ)
    (hnd : (pre ++ suf).Nodup)
    (hpos : ∀ a ∈ pre ++ suf, 0 < a)
    (hmax_le : ∀ i < pre.length, pre.getD i 0 ≤ maxSeen)
    (hmax_ex : 0 < maxSeen → ∃ i < pre.length, pre.getD i 0 = maxSeen)
    (hnm_le : ∀ i j, i < j → j < pre.length → pre.getD j 0 < pre.getD i 0 → pre.getD j 0 ≤ nonMax)
    (hnm_ex : 0 < nonMax → ∃ i j, i < j ∧ j < pre.length ∧ pre.getD j 0 < pre.getD i 0 ∧ pre.getD j 0 = nonMax) :
    avoids321FastAux maxSeen nonMax suf = true ↔
      (∀ i j k, i < j → j < k → k < (pre ++ suf).length → pre.length ≤ k →
        ¬ ((pre ++ suf).getD i 0 > (pre ++ suf).getD j 0 ∧
           (pre ++ suf).getD j 0 > (pre ++ suf).getD k 0)) := by
  induction suf generalizing pre maxSeen nonMax with
  | nil =>
    simp only [avoids321FastAux, List.append_nil, true_iff]
    intro i j k _ _ hk hle; omega
  | cons x xs ih =>
    have hx_pos : 0 < x := hpos x (by simp)
    have hget_pre : ∀ i < pre.length, (pre ++ x :: xs).getD i 0 = pre.getD i 0 := by
      intro i hi; simp [List.getD, List.getElem?_append_left hi]
    have hget_x : (pre ++ x :: xs).getD pre.length 0 = x := by simp [List.getD]
    have hsplit : (pre ++ [x]) ++ xs = pre ++ x :: xs := by simp
    have hnd' : ((pre ++ [x]) ++ xs).Nodup := by simpa [hsplit] using hnd
    have hx_not_pre : x ∉ pre := by
      have := hnd
      rw [List.nodup_append] at this
      exact fun hx => this.2.2 x hx x (List.mem_cons_self ..) rfl
    have hget_p : ∀ i < (pre ++ [x]).length, (pre ++ [x]).getD i 0 = (pre ++ x :: xs).getD i 0 := by
      intro i hi
      by_cases h : i < pre.length
      · simp [List.getD, List.getElem?_append_left h]
      · have : i = pre.length := by simp at hi; omega
        subst this; simp [List.getD]
    simp only [avoids321FastAux]
    by_cases hlt_nm : x < nonMax
    · rw [if_pos hlt_nm]
      simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
      obtain ⟨i, j, hij, hj, hji, hjeq⟩ := hnm_ex (by omega)
      refine ⟨i, j, pre.length, hij, hj, by simp, le_rfl, ?_, ?_⟩
      · rw [hget_pre i (by omega), hget_pre j hj]; exact hji
      · rw [hget_pre j hj, hget_x]; omega
    · rw [if_neg hlt_nm]
      have hno_k_eq : ∀ i j, i < j → j < pre.length →
          ¬ ((pre ++ x :: xs).getD i 0 > (pre ++ x :: xs).getD j 0 ∧
             (pre ++ x :: xs).getD j 0 > (pre ++ x :: xs).getD pre.length 0) := by
        intro i j hij hj ⟨h1, h2⟩
        rw [hget_pre i (by omega), hget_pre j hj] at h1
        rw [hget_pre j hj, hget_x] at h2
        have := hnm_le i j hij hj h1; omega
      have hpos' : ∀ a ∈ (pre ++ [x]) ++ xs, 0 < a := by simpa [hsplit] using hpos
      have hstep : ∀ m' nm',
          (∀ i < (pre ++ [x]).length, (pre ++ [x]).getD i 0 ≤ m') →
          (0 < m' → ∃ i < (pre ++ [x]).length, (pre ++ [x]).getD i 0 = m') →
          (∀ i j, i < j → j < (pre ++ [x]).length → (pre ++ [x]).getD j 0 < (pre ++ [x]).getD i 0 → (pre ++ [x]).getD j 0 ≤ nm') →
          (0 < nm' → ∃ i j, i < j ∧ j < (pre ++ [x]).length ∧ (pre ++ [x]).getD j 0 < (pre ++ [x]).getD i 0 ∧ (pre ++ [x]).getD j 0 = nm') →
          (avoids321FastAux m' nm' xs = true ↔
            ∀ i j k, i < j → j < k → k < (pre ++ x :: xs).length → pre.length ≤ k →
              ¬ ((pre ++ x :: xs).getD i 0 > (pre ++ x :: xs).getD j 0 ∧
                 (pre ++ x :: xs).getD j 0 > (pre ++ x :: xs).getD k 0)) := by
        intro m' nm' h1 h2 h3 h4
        rw [ih (pre ++ [x]) m' nm' hnd' hpos' h1 h2 h3 h4, hsplit]
        constructor
        · intro h i j k hij hjk hk hlek
          by_cases heq : k = pre.length
          · subst heq; exact hno_k_eq i j hij hjk
          · exact h i j k hij hjk hk (by simp; omega)
        · intro h i j k hij hjk hk hlek
          exact h i j k hij hjk hk (by simp at hlek; omega)
      by_cases hgt_m : maxSeen < x
      · rw [if_pos hgt_m]
        refine hstep x nonMax ?_ ?_ ?_ ?_
        · intro i hi
          rw [hget_p i hi]
          by_cases h : i < pre.length
          · rw [hget_pre i h]; exact le_trans (hmax_le i h) hgt_m.le
          · have : i = pre.length := by simp at hi; omega
            subst this; rw [hget_x]
        · intro _; exact ⟨pre.length, by simp, by simp [List.getD]⟩
        · intro i j hij hj hji
          by_cases hjl : j < pre.length
          · rw [hget_p j hj] at hji ⊢; rw [hget_p i (by omega)] at hji
            rw [hget_pre j hjl] at hji ⊢; rw [hget_pre i (by omega)] at hji
            exact hnm_le i j hij hjl hji
          · have : j = pre.length := by simp at hj; omega
            subst this
            rw [hget_p pre.length hj, hget_x, hget_p i (by omega), hget_pre i hij] at hji
            have := hmax_le i hij; omega
        · intro hp
          obtain ⟨i, j, hij, hj, hji, heq⟩ := hnm_ex hp
          refine ⟨i, j, hij, by simp; omega, ?_, ?_⟩
          · rw [hget_p i (by simp; omega), hget_p j (by simp; omega), hget_pre i (by omega), hget_pre j hj]; exact hji
          · rw [hget_p j (by simp; omega), hget_pre j hj]; exact heq
      · rw [if_neg hgt_m]
        push Not at hgt_m
        have hposm : 0 < maxSeen := lt_of_lt_of_le hx_pos hgt_m
        obtain ⟨im, him, himeq⟩ := hmax_ex hposm
        have hne_xm : x ≠ maxSeen := by
          intro heq
          apply hx_not_pre
          have hget_im : pre[im] = maxSeen := by
            simpa [List.getD, List.getElem?_eq_getElem him] using himeq
          rw [heq, ← hget_im]
          exact List.getElem_mem him
        refine hstep maxSeen x ?_ ?_ ?_ ?_
        · intro i hi
          rw [hget_p i hi]
          by_cases h : i < pre.length
          · rw [hget_pre i h]; exact hmax_le i h
          · have : i = pre.length := by simp at hi; omega
            subst this; rw [hget_x]; exact hgt_m
        · intro _; exact ⟨im, by simp; omega, by rw [hget_p im (by simp; omega), hget_pre im him, himeq]⟩
        · intro i j hij hj hji
          by_cases hjl : j < pre.length
          · rw [hget_p j hj] at hji ⊢; rw [hget_p i (by omega)] at hji
            rw [hget_pre j hjl] at hji ⊢; rw [hget_pre i (by omega)] at hji
            exact le_trans (hnm_le i j hij hjl hji) (by omega)
          · have : j = pre.length := by simp at hj; omega
            subst this; rw [hget_p pre.length hj, hget_x]
        · intro _
          refine ⟨im, pre.length, him, by simp, ?_, ?_⟩
          · rw [hget_p im (by simp; omega), hget_pre im him, himeq, hget_p pre.length (by simp), hget_x]; omega
          · rw [hget_p pre.length (by simp), hget_x]

private theorem avoids321Fast_eq (l : List ℕ) (hnd : l.Nodup) (hpos : ∀ a ∈ l, 0 < a) :
    avoids321Fast l = Avoids321 l := by
  have h1 : avoids321Fast l = true ↔
      ∀ i j k, i < j → j < k → k < l.length →
        ¬ (l.getD i 0 > l.getD j 0 ∧ l.getD j 0 > l.getD k 0) := by
    have h := avoids321FastAux_iff [] l 0 0 (by simpa using hnd) (by simpa using hpos)
      (fun i hi => by simp at hi) (fun h => by omega)
      (fun i j _ hj => by simp at hj) (fun h => by omega)
    simpa [avoids321Fast] using h
  have h2 : Avoids321 l = true ↔
      ∀ i j k, i < j → j < k → k < l.length →
        ¬ (l.getD i 0 > l.getD j 0 ∧ l.getD j 0 > l.getD k 0) := by
    simp only [Avoids321, List.all_eq_true, List.mem_range, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not]
    constructor
    · intro h i j k hij hjk hk ⟨h1', h2'⟩
      have hi := h i (by omega) j (by omega) k hk
      change ((¬ i < j ∨ ¬ j < k) ∨ ¬ l.getD i 0 > l.getD j 0) ∨ ¬ l.getD j 0 > l.getD k 0 at hi
      omega
    · intro h i hi j hj k hk
      change ((¬ i < j ∨ ¬ j < k) ∨ ¬ l.getD i 0 > l.getD j 0) ∨ ¬ l.getD j 0 > l.getD k 0
      by_cases hij : i < j
      · by_cases hjk : j < k
        · by_cases h1' : l.getD i 0 > l.getD j 0
          · right; exact fun h2' => h i j k hij hjk hk ⟨h1', h2'⟩
          · left; right; exact h1'
        · left; left; right; exact hjk
      · left; left; left; exact hij
  exact Bool.eq_iff_iff.mpr (h1.trans h2.symm)

private theorem perm_filter_append_not (p : ℕ → Bool) (xs : List ℕ) :
    (xs.filter p ++ xs.filter (fun x => !p x)).Perm xs := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    cases hp : p a
    · simp only [List.filter_cons, hp, Bool.not_false, if_true]
      exact List.perm_middle.trans (ih.cons a)
    · simp only [List.filter_cons, hp, Bool.not_true, if_true, List.cons_append]
      exact ih.cons a

def fastParityPerms (n : ℕ) : List (List ℕ) :=
  let odds := (List.range' 1 n).filter (fun x => x % 2 == 1)
  let evens := (List.range' 1 n).filter (fun x => x % 2 == 0)
  (perms odds).flatMap fun o => (perms evens).map fun e => interleave o e

private theorem fastCount_eq_count (n : ℕ) :
    ((fastParityPerms n).filter avoids321Fast).length = count n := by
  set r := List.range' 1 n
  set odds := r.filter (fun x => x % 2 == 1)
  set evens := r.filter (fun x => x % 2 == 0)
  have hlen_oe : odds.length = evens.length ∨ odds.length = evens.length + 1 := by
    have haux : ∀ m s : ℕ, ((List.range' s m).filter (fun x => x % 2 == s % 2)).length = (m + 1) / 2 ∧
        ((List.range' s m).filter (fun x => x % 2 == (s + 1) % 2)).length = m / 2 := by
      intro m
      induction m with
      | zero => intro s; simp
      | succ m ih =>
        intro s
        have := ih (s + 1)
        simp only [List.range'_succ, List.filter_cons, beq_iff_eq]
        have hs1 : (s + 1 + 1) % 2 = s % 2 := by omega
        rw [hs1] at this
        have hsne : ¬ (s % 2 = (s + 1) % 2) := by omega
        simp [hsne, this.1, this.2]
        omega
    have h := haux n 1
    have h1 : (1 : ℕ) % 2 = 1 := rfl
    have h2 : (1 + 1 : ℕ) % 2 = 0 := rfl
    rw [h1, h2] at h
    change odds.length = (n + 1) / 2 ∧ evens.length = n / 2 at h
    omega
  have hr_nd : r.Nodup := List.nodup_range' ..
  have hfp_nd : (fastParityPerms n).Nodup := by
    simp only [fastParityPerms, List.nodup_flatMap]
    refine ⟨fun o ho => ?_, ?_⟩
    · refine ((perms_nodup (hr_nd.filter _)).map_on ?_)
      intro e1 he1 e2 he2 heq
      have h1 : o.length = e1.length ∨ o.length = e1.length + 1 := by
        rw [(perm_of_mem_perms ho).length_eq, (perm_of_mem_perms he1).length_eq]; exact hlen_oe
      have h2 : o.length = e2.length ∨ o.length = e2.length + 1 := by
        rw [(perm_of_mem_perms ho).length_eq, (perm_of_mem_perms he2).length_eq]; exact hlen_oe
      have := congrArg splitEven heq
      rwa [splitEven_interleave o e1 h1, splitEven_interleave o e2 h2] at this
    · refine (perms_nodup (hr_nd.filter _)).imp_of_mem fun {o1 o2} ho1 ho2 hne =>
        List.disjoint_left.mpr fun l hl1 hl2 => ?_
      simp only [List.mem_map] at hl1 hl2
      obtain ⟨e1, he1, rfl⟩ := hl1
      obtain ⟨e2, he2, hEq⟩ := hl2
      have h1 : o1.length = e1.length ∨ o1.length = e1.length + 1 := by
        rw [(perm_of_mem_perms ho1).length_eq, (perm_of_mem_perms he1).length_eq]; exact hlen_oe
      have h2 : o2.length = e2.length ∨ o2.length = e2.length + 1 := by
        rw [(perm_of_mem_perms ho2).length_eq, (perm_of_mem_perms he2).length_eq]; exact hlen_oe
      have := congrArg splitOdd hEq
      rw [splitOdd_interleave o2 e2 h2, splitOdd_interleave o1 e1 h1] at this
      exact hne this.symm
  have hmem_eq : ∀ l : List ℕ,
      l ∈ (fastParityPerms n).filter avoids321Fast ↔
      l ∈ (perms r).filter (fun l => ParityAlt l && Avoids321 l) := by
    intro l
    simp only [List.mem_filter, Bool.and_eq_true]
    constructor
    · rintro ⟨hl, hfast⟩
      simp only [fastParityPerms, List.mem_flatMap, List.mem_map] at hl
      obtain ⟨o, ho, e, he, rfl⟩ := hl
      have hop := perm_of_mem_perms ho
      have hep := perm_of_mem_perms he
      have hlen : o.length = e.length ∨ o.length = e.length + 1 := by
        rw [hop.length_eq, hep.length_eq]; exact hlen_oe
      have hp_oe : (o ++ e).Perm r := by
        have hpart : (odds ++ evens).Perm r := by
          have := perm_filter_append_not (fun x => x % 2 == 1) r
          have hnot : r.filter (fun x => !(x % 2 == 1)) = evens := by
            refine List.filter_congr fun x _ => ?_
            rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;> simp [hx]
          simpa [hnot] using this
        exact (hop.append hep).trans hpart
      have hperm_r : (interleave o e).Perm r := (perm_interleave o e).trans hp_oe
      have hpa : ParityAlt (interleave o e) = true :=
        parityAlt_interleave o e
          (fun x hx => by simpa using (List.mem_filter.mp (hop.subset hx)).2)
          (fun y hy => by simpa using (List.mem_filter.mp (hep.subset hy)).2) hlen
      have hav : Avoids321 (interleave o e) = true := by
        have hnd := hperm_r.nodup_iff.mpr hr_nd
        have hpos : ∀ a ∈ interleave o e, 0 < a := fun a ha => by
          have := hperm_r.subset ha; simp only [r, List.mem_range'] at this; omega
        rwa [← avoids321Fast_eq _ hnd hpos]
      exact ⟨mem_perms_iff.mpr hperm_r, hpa, hav⟩
    · rintro ⟨hl, hpa, hav⟩
      have hperm_r := mem_perms_iff.mp hl
      have ho_perm : (splitOdd l).Perm odds := by
        rw [← filter_splitOdd_eq l hpa]; exact hperm_r.filter _
      have he_perm : (splitEven l).Perm evens := by
        rw [← filter_splitEven_eq l hpa]; exact hperm_r.filter _
      have hmem_fp : l ∈ fastParityPerms n := by
        simp only [fastParityPerms, List.mem_flatMap, List.mem_map]
        exact ⟨splitOdd l, mem_perms_iff.mpr ho_perm, splitEven l, mem_perms_iff.mpr he_perm,
          interleave_split l⟩
      have hnd := hperm_r.nodup_iff.mpr hr_nd
      have hpos : ∀ a ∈ l, 0 < a := fun a ha => by
        have := hperm_r.subset ha; simp only [r, List.mem_range'] at this; omega
      rw [avoids321Fast_eq l hnd hpos]
      exact ⟨hmem_fp, hav⟩
  have hlhs_nd : ((fastParityPerms n).filter avoids321Fast).Nodup := hfp_nd.filter _
  have hrhs_nd : ((perms r).filter (fun l => ParityAlt l && Avoids321 l)).Nodup :=
    (perms_nodup hr_nd).filter _
  have hfin : ((fastParityPerms n).filter avoids321Fast).toFinset =
      ((perms r).filter (fun l => ParityAlt l && Avoids321 l)).toFinset := by
    ext l
    simp only [List.mem_toFinset]
    exact hmem_eq l
  rw [← List.toFinset_card_of_nodup hlhs_nd, hfin, List.toFinset_card_of_nodup hrhs_nd]
  rfl

end Mo424040Aux

theorem OMA.solution : type_of% @OMA.S_mo_424040.main := by
  intro n hn
  rw [← Mo424040Aux.fastCount_eq_count]
  have ⟨h1, h7⟩ := Finset.mem_Icc.mp hn
  interval_cases n <;> decide +kernel

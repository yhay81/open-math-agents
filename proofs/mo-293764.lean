import OMAStatements.S_mo_293764
import Mathlib

open OMA.S_mo_293764 ArithmeticFunction

private def tbl1 : List ℤ :=
  [0, 1, 3, 4, 7, 6, 12, 8, 15, 13, 18, 12, 28, 14, 24, 24, 31, 18, 39, 20, 42,
   32, 36, 24, 60, 31, 42, 40, 56, 30, 72, 32, 63, 48, 54, 48, 91, 38, 60, 56, 90,
   42, 96, 44, 84, 78, 72, 48, 124, 57, 93, 72, 98, 54, 120, 72, 120, 80, 90, 60, 168]

private def tbl3 : List ℤ :=
  [0, 1, 9, 28, 73, 126, 252, 344, 585, 757, 1134, 1332, 2044, 2198, 3096, 3528, 4681, 4914,
   6813, 6860, 9198, 9632, 11988, 12168, 16380, 15751, 19782, 20440, 25112, 24390, 31752,
   29792, 37449, 37296, 44226, 43344, 55261, 50654, 61740, 61544, 73710, 68922, 86688,
   79508, 97236, 95382, 109512, 103824, 131068, 117993, 141759, 137592, 160454, 148878,
   183960, 167832, 201240, 192080, 219510, 205380, 257544]

private def tbl5 : List ℤ :=
  [0, 1, 33, 244, 1057, 3126, 8052, 16808, 33825, 59293, 103158, 161052, 257908, 371294,
   554664, 762744, 1082401, 1419858, 1956669, 2476100, 3304182, 4101152, 5314716, 6436344,
   8253300, 9768751, 12252702, 14408200, 17766056, 20511150, 25170552, 28629152, 34636833,
   39296688, 46855314, 52541808, 62672701, 69343958, 81711300, 90595736, 105736950,
   115856202, 135338016, 147008444, 170231964, 185349918, 212399352, 229345008, 264105844,
   282492057, 322368783, 346445352, 392457758, 418195494, 475470600, 503448552, 568530600,
   604168400, 676867950, 714924300, 806220408]

private def sigFast (k n : ℕ) : ℤ :=
  (List.range n).foldl (fun acc j =>
    let d := j + 1
    if n % d = 0 then acc + (d : ℤ) ^ k else acc) 0

private lemma sigma_eq_sigFast (k n : ℕ) : ((sigma k n : ℕ) : ℤ) = sigFast k n := by
  have hfold : ∀ (l : List ℕ) (init : ℤ),
      l.foldl (fun acc j => if n % (j + 1) = 0 then acc + ((j + 1 : ℕ) : ℤ) ^ k else acc) init =
      init + ((l.filter (fun j => decide (n % (j + 1) = 0))).map (fun j => ((j + 1 : ℕ) : ℤ) ^ k)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a l ih =>
      intro init
      simp only [List.foldl_cons, List.filter_cons]
      by_cases h : n % (a + 1) = 0
      · simp only [h, ↓reduceIte, decide_true, List.map_cons, List.sum_cons, ih]
        ring
      · simp only [h, ↓reduceIte, decide_false, Bool.false_eq_true, ih]
  rw [sigFast, hfold, zero_add]
  have hdiv : ((sigma k n : ℕ) : ℤ) = ∑ d ∈ n.divisors, (d : ℤ) ^ k := by
    rw [sigma_apply]; push_cast; rfl
  rw [hdiv]
  have hset : n.divisors =
      (((List.range n).filter (fun j => decide (n % (j + 1) = 0))).map (· + 1)).toFinset := by
    ext d
    simp only [Nat.mem_divisors, List.mem_toFinset, List.mem_map, List.mem_filter,
      List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨hdvd, hn0⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0)
      have hd_le : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
      exact ⟨d - 1, ⟨by omega, by rw [show d - 1 + 1 = d by omega]; exact Nat.mod_eq_zero_of_dvd hdvd⟩, by omega⟩
    · rintro ⟨j, ⟨hj, hmod⟩, rfl⟩
      exact ⟨Nat.dvd_of_mod_eq_zero hmod, by omega⟩
  rw [hset]
  have hnodup : (((List.range n).filter (fun j => decide (n % (j + 1) = 0))).map (· + 1)).Nodup :=
    (List.nodup_range.filter _).map (fun _ _ h => by omega)
  rw [List.sum_toFinset _ hnodup, List.map_map]
  rfl

private lemma check_tbl1 : (List.range 61).all (fun n => decide (sigFast 1 n = tbl1.getD n 0)) = true := by
  decide
private lemma check_tbl3 : (List.range 61).all (fun n => decide (sigFast 3 n = tbl3.getD n 0)) = true := by
  decide
private lemma check_tbl5 : (List.range 61).all (fun n => decide (sigFast 5 n = tbl5.getD n 0)) = true := by
  decide

private lemma sigma1_eq (n : ℕ) (hn : n ≤ 60) : ((sigma 1 n : ℕ) : ℤ) = tbl1.getD n 0 := by
  rw [sigma_eq_sigFast]
  exact of_decide_eq_true (List.all_eq_true.mp check_tbl1 n (List.mem_range.mpr (by omega)))

private lemma sigma3_eq (n : ℕ) (hn : n ≤ 60) : ((sigma 3 n : ℕ) : ℤ) = tbl3.getD n 0 := by
  rw [sigma_eq_sigFast]
  exact of_decide_eq_true (List.all_eq_true.mp check_tbl3 n (List.mem_range.mpr (by omega)))

private lemma sigma5_eq (n : ℕ) (hn : n ≤ 60) : ((sigma 5 n : ℕ) : ℤ) = tbl5.getD n 0 := by
  rw [sigma_eq_sigFast]
  exact of_decide_eq_true (List.all_eq_true.mp check_tbl5 n (List.mem_range.mpr (by omega)))

private def convTbl (t1 t2 : List ℤ) (n : ℕ) : ℤ :=
  (List.range (n - 1)).foldl (fun acc j => acc + t1.getD (j + 1) 0 * t2.getD (n - (j + 1)) 0) 0

private lemma conv_eq_convTbl (n : ℕ) (hn : n ≤ 60) (k l : ℕ) (tk tl : List ℤ)
    (hk : ∀ m ≤ 60, ((sigma k m : ℕ) : ℤ) = tk.getD m 0)
    (hl : ∀ m ≤ 60, ((sigma l m : ℕ) : ℤ) = tl.getD m 0) :
    conv k l n = convTbl tk tl n := by
  have hfold : ∀ (ls : List ℕ) (init : ℤ),
      ls.foldl (fun acc j => acc + tk.getD (j + 1) 0 * tl.getD (n - (j + 1)) 0) init =
      init + (ls.map (fun j => tk.getD (j + 1) 0 * tl.getD (n - (j + 1)) 0)).sum := by
    intro ls
    induction ls with
    | nil => intro init; simp
    | cons a ls ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
  rw [convTbl, hfold, zero_add, conv]
  have hset : Finset.Ico 1 n = ((List.range (n - 1)).map (· + 1)).toFinset := by
    ext m
    simp only [Finset.mem_Ico, List.mem_toFinset, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨m - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega
  rw [hset, List.sum_toFinset _ (List.nodup_range.map (fun _ _ h => by omega)), List.map_map]
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  simp only [Function.comp_apply]
  rw [hk (j + 1) (by omega), hl (n - (j + 1)) (by omega)]

set_option maxRecDepth 4096 in
private lemma check_conv11 :
    (List.range 60).all (fun j =>
      let n := j + 1
      decide (12 * convTbl tbl1 tbl1 n = 5 * tbl3.getD n 0 + (1 - 6 * (n : ℤ)) * tbl1.getD n 0)) = true := by
  decide

set_option maxRecDepth 4096 in
private lemma check_conv13 :
    (List.range 60).all (fun j =>
      let n := j + 1
      decide (240 * convTbl tbl1 tbl3 n =
        21 * tbl5.getD n 0 - 10 * (3 * (n : ℤ) - 1) * tbl3.getD n 0 - tbl1.getD n 0)) = true := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_293764.main := by
  intro n hn
  rw [Finset.mem_Icc] at hn
  rcases hn with ⟨hn1, hn60⟩
  constructor
  · rw [conv_eq_convTbl n hn60 1 1 tbl1 tbl1 sigma1_eq sigma1_eq,
        sigma3_eq n hn60, sigma1_eq n hn60]
    have := List.all_eq_true.mp check_conv11 (n - 1) (List.mem_range.mpr (by omega))
    simpa [show n - 1 + 1 = n by omega] using of_decide_eq_true this
  · rw [conv_eq_convTbl n hn60 1 3 tbl1 tbl3 sigma1_eq sigma3_eq,
        sigma5_eq n hn60, sigma3_eq n hn60, sigma1_eq n hn60]
    have := List.all_eq_true.mp check_conv13 (n - 1) (List.mem_range.mpr (by omega))
    simpa [show n - 1 + 1 = n by omega] using of_decide_eq_true this

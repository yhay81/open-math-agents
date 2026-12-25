import OMAStatements.S_mo_408581
import Mathlib

open OMA.S_mo_408581

private def det4 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : R :=
  M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
           M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
           M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
  M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
           M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
           M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
  M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
           M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
           M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
  M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
           M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
           M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0))

private lemma det_fin_four {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det = det4 M := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, det4,
    show Fin.succ (0 : Fin 3) = (1 : Fin 4) from rfl,
    show Fin.succ (1 : Fin 3) = (2 : Fin 4) from rfl,
    show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl,
    show Fin.succAbove (0 : Fin 4) 0 = 1 from rfl,
    show Fin.succAbove (0 : Fin 4) 1 = 2 from rfl,
    show Fin.succAbove (0 : Fin 4) 2 = 3 from rfl,
    show Fin.succAbove (1 : Fin 4) 0 = 0 from rfl,
    show Fin.succAbove (1 : Fin 4) 1 = 2 from rfl,
    show Fin.succAbove (1 : Fin 4) 2 = 3 from rfl,
    show Fin.succAbove (2 : Fin 4) 0 = 0 from rfl,
    show Fin.succAbove (2 : Fin 4) 1 = 1 from rfl,
    show Fin.succAbove (2 : Fin 4) 2 = 3 from rfl,
    show Fin.succAbove (3 : Fin 4) 0 = 0 from rfl,
    show Fin.succAbove (3 : Fin 4) 1 = 1 from rfl,
    show Fin.succAbove (3 : Fin 4) 2 = 2 from rfl]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl]
  ring

private def nextRow (row : List ℕ) : List ℕ :=
  1 :: (List.zipWith (· + ·) row row.tail) ++ [1]

private def binomRev : ℕ → List (List ℕ)
  | 0 => [[1]]
  | n + 1 =>
    match binomRev n with
    | [] => [[1]]
    | r :: rs => nextRow r :: r :: rs

private lemma binomRev_spec (n : ℕ) :
    ∃ rs, binomRev n = (List.ofFn fun k : Fin (n + 1) => Nat.choose n k.val) :: rs ∧
      (binomRev n).length = n + 1 ∧
      ∀ i ≤ n, (binomRev n).reverse.getD i [] = List.ofFn fun k : Fin (i + 1) => Nat.choose i k.val := by
  induction n with
  | zero =>
    refine ⟨[], ?_, rfl, ?_⟩
    · simp only [binomRev, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Nat.choose_self]
    · intro i hi
      rw [show i = 0 by omega]
      rfl
  | succ n ih =>
    rcases ih with ⟨rs, hhead, hlen, hrev⟩
    have hrs : rs.length = n := by
      have := hlen; rw [hhead] at this; simp only [List.length_cons] at this; omega
    have hnext : nextRow (List.ofFn fun k : Fin (n + 1) => Nat.choose n k.val) =
        List.ofFn fun k : Fin (n + 2) => Nat.choose (n + 1) k.val := by
      apply List.ext_getElem
      · simp [nextRow, List.length_zipWith]
      · intro i hi1 hi2
        have hi_lt : i < n + 2 := by simpa only [List.length_ofFn] using hi2
        rw [List.getElem_ofFn]
        cases i with
        | zero => simp [nextRow]
        | succ i =>
          by_cases hlast : i = n
          · subst hlast
            simp [nextRow, List.getElem_append_right, List.length_zipWith]
          · have hilt : i < n := by omega
            have hzip_len : i < (List.zipWith (· + ·)
                (List.ofFn fun k : Fin (n + 1) => Nat.choose n k.val)
                (List.ofFn fun k : Fin (n + 1) => Nat.choose n k.val).tail).length := by
              simp [List.length_zipWith]; omega
            change (List.zipWith (· + ·)
              (List.ofFn fun k : Fin (n + 1) => Nat.choose n k.val)
              (List.ofFn fun k : Fin (n + 1) => Nat.choose n k.val).tail ++ [1])[i]'(by
                rw [List.length_append]; omega) = Nat.choose (n + 1) (i + 1)
            rw [List.getElem_append_left hzip_len, List.getElem_zipWith,
              List.getElem_tail, List.getElem_ofFn, List.getElem_ofFn]
            exact (Nat.choose_succ_succ n i).symm
    refine ⟨(List.ofFn fun k : Fin (n + 1) => Nat.choose n k.val) :: rs, ?_, ?_, ?_⟩
    · rw [binomRev, hhead]; dsimp only; rw [hnext]
    · rw [binomRev, hhead]; dsimp only; simp only [List.length_cons, hrs]
    · intro i hi
      have hrv : (binomRev (n + 1)).reverse =
          (binomRev n).reverse ++ [List.ofFn fun k : Fin (n + 2) => Nat.choose (n + 1) k.val] := by
        rw [binomRev, hhead]; dsimp only; rw [hnext, List.reverse_cons, ← hhead]
      rw [hrv]
      by_cases hlt : i ≤ n
      · have hlen_rev : i < (binomRev n).reverse.length := by rw [List.length_reverse, hlen]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen_rev,
          ← List.getD_eq_getElem?_getD, hrev i hlt]
      · have heq : i = n + 1 := by omega
        subst heq
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [List.length_reverse, hlen])]
        simp [List.length_reverse, hlen]

private def binomTab : List (List ℕ) := (binomRev 17).reverse

private lemma getD_binomTab (n k : ℕ) (hn : n ≤ 17) (hk : k ≤ n) :
    Nat.choose n k = (binomTab.getD n []).getD k 0 := by
  rcases binomRev_spec 17 with ⟨_, _, _, hrev⟩
  rw [binomTab, hrev n hn, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega), Option.getD_some, List.getElem_ofFn]

private def rNum (k x : ℕ) : ℕ :=
  (List.range k).foldl (fun acc j => acc * (x + (j + 1)) ^ min (j + 1) (k - (j + 1))) 1

private def rDen (k : ℕ) : ℕ :=
  (List.range k).foldl (fun acc j => acc * (j + 1) ^ min (j + 1) (k - (j + 1))) 1

private lemma r_eq_div (k x : ℕ) : r k x = (rNum k x : ℚ) / (rDen k : ℚ) := by
  have hprod : ∀ (f : ℕ → ℕ) (l : List ℕ) (init : ℕ),
      l.foldl (fun acc j => acc * f j) init = init * (l.map f).prod := by
    intro f l
    induction l with
    | nil => intro init; simp
    | cons a l ih => intro init; simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih]; ring
  rw [rNum, rDen, hprod, hprod, one_mul, one_mul, r]
  have hset : Finset.Icc 1 k = ((List.range k).map (· + 1)).toFinset := by
    ext j; simp only [Finset.mem_Icc, List.mem_toFinset, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨j - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [hset, List.prod_toFinset _ (List.nodup_range.map (fun _ _ h => by omega)), List.map_map]
  have hgen : ∀ (l : List ℕ),
      (l.map fun i => ((x : ℚ) + ((i + 1 : ℕ) : ℚ)) ^ min (i + 1) (k - (i + 1)) /
        ((i + 1 : ℕ) : ℚ) ^ min (i + 1) (k - (i + 1))).prod =
      (((l.map fun i => (x + (i + 1)) ^ min (i + 1) (k - (i + 1))).prod : ℕ) : ℚ) /
      (((l.map fun i => (i + 1) ^ min (i + 1) (k - (i + 1))).prod : ℕ) : ℚ) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, ih, Nat.cast_mul, Nat.cast_pow]
      rw [div_mul_div_comm, ← Nat.cast_add]
  have hh := hgen (List.range k)
  simpa only [List.map_map, Function.comp_def, div_pow, Nat.cast_add] using hh

private def entryZ (k x i j : ℕ) : ℤ :=
  ((binomTab.getD (x + k / 2 + i + j) []).getD (k / 2 + j) 0 : ℤ)

private def dZ (k x : ℕ) : ℤ :=
  match (k - 1) / 2 with
  | 0 => entryZ k x 0 0
  | 1 => entryZ k x 0 0 * entryZ k x 1 1 - entryZ k x 0 1 * entryZ k x 1 0
  | 2 =>
    entryZ k x 0 0 * (entryZ k x 1 1 * entryZ k x 2 2 - entryZ k x 1 2 * entryZ k x 2 1) -
    entryZ k x 0 1 * (entryZ k x 1 0 * entryZ k x 2 2 - entryZ k x 1 2 * entryZ k x 2 0) +
    entryZ k x 0 2 * (entryZ k x 1 0 * entryZ k x 2 1 - entryZ k x 1 1 * entryZ k x 2 0)
  | _ =>
    let e := entryZ k x
    e 0 0 * (e 1 1 * (e 2 2 * e 3 3 - e 2 3 * e 3 2) -
             e 1 2 * (e 2 1 * e 3 3 - e 2 3 * e 3 1) +
             e 1 3 * (e 2 1 * e 3 2 - e 2 2 * e 3 1)) -
    e 0 1 * (e 1 0 * (e 2 2 * e 3 3 - e 2 3 * e 3 2) -
             e 1 2 * (e 2 0 * e 3 3 - e 2 3 * e 3 0) +
             e 1 3 * (e 2 0 * e 3 2 - e 2 2 * e 3 0)) +
    e 0 2 * (e 1 0 * (e 2 1 * e 3 3 - e 2 3 * e 3 1) -
             e 1 1 * (e 2 0 * e 3 3 - e 2 3 * e 3 0) +
             e 1 3 * (e 2 0 * e 3 1 - e 2 1 * e 3 0)) -
    e 0 3 * (e 1 0 * (e 2 1 * e 3 2 - e 2 2 * e 3 1) -
             e 1 1 * (e 2 0 * e 3 2 - e 2 2 * e 3 0) +
             e 1 2 * (e 2 0 * e 3 1 - e 2 1 * e 3 0))

private lemma check_all :
    (List.range 7).all (fun k' =>
      let k := k' + 1
      (List.range 9).all (fun x =>
        decide ((rNum k x : ℤ) = dZ k x * (rDen k : ℤ) ∧ 0 < rDen k))) = true := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_408581.main := by
  intro k x hk1 hk7 hx
  have hchk := of_decide_eq_true
    (List.all_eq_true.mp
      (List.all_eq_true.mp check_all (k - 1) (List.mem_range.mpr (by omega)))
      x (List.mem_range.mpr (by omega)))
  simp only [show k - 1 + 1 = k by omega] at hchk
  have hden_ne : (rDen k : ℚ) ≠ 0 := by exact_mod_cast (show rDen k ≠ 0 by omega)
  rw [r_eq_div, div_eq_iff hden_ne]
  have hD : D k x = (dZ k x : ℚ) := by
    rw [D]
    have hent : ∀ i j : Fin ((k - 1) / 2 + 1),
        ((Nat.choose (x + k / 2 + (i : ℕ) + (j : ℕ)) (k / 2 + (j : ℕ)) : ℕ) : ℚ) =
        (entryZ k x (i : ℕ) (j : ℕ) : ℚ) := by
      intro i j
      have hn : x + k / 2 + (i : ℕ) + (j : ℕ) ≤ 17 := by
        have := i.isLt; have := j.isLt; omega
      have hkk : k / 2 + (j : ℕ) ≤ x + k / 2 + (i : ℕ) + (j : ℕ) := by omega
      rw [getD_binomTab _ _ hn hkk, entryZ]
      push_cast; rfl
    have hmat : (Matrix.of fun i j : Fin ((k - 1) / 2 + 1) =>
        ((Nat.choose (x + k / 2 + (i : ℕ) + (j : ℕ)) (k / 2 + (j : ℕ)) : ℕ) : ℚ)) =
        (Matrix.of fun i j : Fin ((k - 1) / 2 + 1) => (entryZ k x (i : ℕ) (j : ℕ) : ℚ)) := by
      ext i j; exact hent i j
    rw [hmat]
    interval_cases k <;>
      (simp [dZ, Matrix.det_fin_two, Matrix.det_fin_three, det_fin_four, det4]; try ring)
  rw [hD]
  exact_mod_cast hchk.1

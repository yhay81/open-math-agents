import OMAStatements.S_mo_513971
import Mathlib

open OMA.S_mo_513971

private def bitPack : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * bitPack bs

private lemma testBit_bitPack_lt (bs : List Bool) (k : ℕ) (hk : k < bs.length) :
    (bitPack bs).testBit k = bs[k] := by
  induction bs generalizing k with
  | nil => simp at hk
  | cons b bs ih =>
    cases k with
    | zero =>
      simp only [bitPack, List.getElem_cons_zero]
      cases b <;> simp [Nat.testBit_zero]
    | succ k =>
      simp only [bitPack, List.getElem_cons_succ]
      have hk' : k < bs.length := by simpa using hk
      have ihk : (bitPack bs).testBit k = bs[k] := ih k hk'
      cases b
      · simpa [Bool.toNat_false, Nat.testBit_succ] using ihk
      · simp only [Bool.toNat_true, Nat.testBit_succ]
        have hd : (1 + 2 * bitPack bs) / 2 = bitPack bs := by omega
        rwa [hd]

private lemma bitPack_lt (bs : List Bool) : bitPack bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitPack]
  | cons b bs ih =>
    simp only [bitPack, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

private def trans3 : List (List Bool) → List (List Bool)
  | [[a, b, c], [d, e, f], [g, h, i]] => [[a, d, g], [b, e, h], [c, f, i]]
  | M => M

private lemma go_empty (x y z : Bool) :
    List.transpose.go [x, y, z] #[] = #[[x], [y], [z]] := by
  unfold List.transpose.go
  rw [Array.mapM_eq_mapM_toList]
  have hm : List.mapM (m := StateM (List Bool)) List.transpose.pop [] [x, y, z] =
      ([], [x, y, z]) := rfl
  change (match (fun s => let (r, s') := List.mapM (m := StateM (List Bool)) List.transpose.pop [] s
      (r.toArray, s')) [x, y, z] with
    | (acc, l) => List.foldl (fun arr a => arr.push [a]) acc l) = #[[x], [y], [z]]
  dsimp only
  rw [hm]
  simp [Array.push]

private lemma go_step (a b c : Bool) (l1 l2 l3 : List Bool) :
    List.transpose.go [a, b, c] #[l1, l2, l3] = #[a :: l1, b :: l2, c :: l3] := by
  unfold List.transpose.go
  rw [Array.mapM_eq_mapM_toList]
  have hm : List.mapM (m := StateM (List Bool)) List.transpose.pop [l1, l2, l3] [a, b, c] =
      ([a :: l1, b :: l2, c :: l3], []) := rfl
  change (match (fun s => let (r, s') := List.mapM (m := StateM (List Bool)) List.transpose.pop [l1, l2, l3] s
      (r.toArray, s')) [a, b, c] with
    | (acc, l) => List.foldl (fun arr x => arr.push [x]) acc l) = #[a :: l1, b :: l2, c :: l3]
  dsimp only
  rw [hm]; rfl

private lemma transpose_eq_trans3 (a b c d e f g h i : Bool) :
    [[a, b, c], [d, e, f], [g, h, i]].transpose = [[a, d, g], [b, e, h], [c, f, i]] := by
  unfold List.transpose
  simp only [List.foldr_cons, List.foldr_nil, go_empty, go_step]

private def ins3 (r : List Bool) : List (List Bool) → List (List Bool)
  | [] => [r]
  | s :: ss => if lexLe r s then r :: s :: ss else s :: ins3 r ss

private def sort3 (M : List (List Bool)) : List (List Bool) :=
  match M with
  | [r0, r1, r2] => ins3 r0 (ins3 r1 [r2])
  | M => M

private lemma rowSort_eq_sort3 (r0 r1 r2 : List Bool) :
    rowSort [r0, r1, r2] = sort3 [r0, r1, r2] := by
  have hins : ∀ (r : List Bool) (ss : List (List Bool)),
      List.orderedInsert (fun x y => lexLe x y = true) r ss = ins3 r ss := by
    intro r ss
    induction ss with
    | nil => rfl
    | cons s ss ih =>
      simp only [List.orderedInsert, ins3, ih]
  unfold rowSort sort3
  simp only [List.insertionSort, List.foldr_cons, List.foldr_nil, hins]
  rfl

private def IsMat3 (M : List (List Bool)) : Prop :=
  ∃ a b c d e f g h i : Bool, M = [[a, b, c], [d, e, f], [g, h, i]]

private lemma sort3_isMat3 {M : List (List Bool)} (hM : IsMat3 M) : IsMat3 (sort3 M) := by
  rcases hM with ⟨a, b, c, d, e, f, g, h, i, rfl⟩
  dsimp only [sort3, ins3]
  cases h1 : lexLe [d, e, f] [g, h, i]
  · simp only [Bool.false_eq_true, ↓reduceIte, ins3]
    cases h2 : lexLe [a, b, c] [g, h, i]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases h3 : lexLe [a, b, c] [d, e, f] <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    · simp only [↓reduceIte]; exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  · simp only [↓reduceIte, ins3]
    cases h2 : lexLe [a, b, c] [d, e, f]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases h3 : lexLe [a, b, c] [g, h, i] <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    · simp only [↓reduceIte]; exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩

private lemma trans3_isMat3 {M : List (List Bool)} (hM : IsMat3 M) : IsMat3 (trans3 M) := by
  rcases hM with ⟨a, b, c, d, e, f, g, h, i, rfl⟩
  exact ⟨a, d, g, b, e, h, c, f, i, rfl⟩

private def colSort3 (M : List (List Bool)) : List (List Bool) :=
  trans3 (sort3 (trans3 M))

private lemma colSort_eq_colSort3 {M : List (List Bool)} (hM : IsMat3 M) :
    colSort M = colSort3 M := by
  have ht1 : M.transpose = trans3 M := by
    rcases hM with ⟨a, b, c, d, e, f, g, h, i, rfl⟩
    exact transpose_eq_trans3 a b c d e f g h i
  have htM : IsMat3 (trans3 M) := trans3_isMat3 hM
  have hs : rowSort (trans3 M) = sort3 (trans3 M) := by
    rcases htM with ⟨a, b, c, d, e, f, g, h, i, heq⟩
    rw [heq]; exact rowSort_eq_sort3 _ _ _
  have hsM : IsMat3 (sort3 (trans3 M)) := sort3_isMat3 htM
  have ht2 : (sort3 (trans3 M)).transpose = trans3 (sort3 (trans3 M)) := by
    rcases hsM with ⟨a, b, c, d, e, f, g, h, i, heq⟩
    rw [heq]; exact transpose_eq_trans3 a b c d e f g h i
  unfold colSort colSort3
  rw [ht1, hs, ht2]

private def iter3 : ℕ → List (List Bool) → List (List Bool)
  | 0, M => M
  | t + 1, M => if t % 2 = 0 then sort3 (iter3 t M) else colSort3 (iter3 t M)

private lemma iter3_isMat3 (t : ℕ) {M : List (List Bool)} (hM : IsMat3 M) :
    IsMat3 (iter3 t M) := by
  induction t with
  | zero => exact hM
  | succ t ih =>
    unfold iter3
    split_ifs
    · exact sort3_isMat3 ih
    · exact trans3_isMat3 (sort3_isMat3 (trans3_isMat3 ih))

private lemma iter_eq_iter3 (t : ℕ) {M : List (List Bool)} (hM : IsMat3 M) :
    iter t M = iter3 t M := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hMt := iter3_isMat3 t hM
    unfold iter iter3
    rw [ih]
    split_ifs
    · rcases hMt with ⟨a, b, c, d, e, f, g, h, i, heq⟩
      rw [heq]; exact rowSort_eq_sort3 _ _ _
    · exact colSort_eq_colSort3 hMt

private def matOfMask (m : ℕ) : List (List Bool) :=
  [[m.testBit 0, m.testBit 1, m.testBit 2],
   [m.testBit 3, m.testBit 4, m.testBit 5],
   [m.testBit 6, m.testBit 7, m.testBit 8]]

private def flatRows (A : Fin 3 → Fin 3 → Bool) : List Bool :=
  [A 0 0, A 0 1, A 0 2, A 1 0, A 1 1, A 1 2, A 2 0, A 2 1, A 2 2]

private def checkMask (m : ℕ) : Bool :=
  let M := iter3 3 (matOfMask m)
  decide (sort3 M = M ∧ colSort3 M = M)

private lemma chk0 : (List.range 64).all (fun k => checkMask k) = true := by decide
private lemma chk1 : (List.range 64).all (fun k => checkMask (64 + k)) = true := by decide
private lemma chk2 : (List.range 64).all (fun k => checkMask (128 + k)) = true := by decide
private lemma chk3 : (List.range 64).all (fun k => checkMask (192 + k)) = true := by decide
private lemma chk4 : (List.range 64).all (fun k => checkMask (256 + k)) = true := by decide
private lemma chk5 : (List.range 64).all (fun k => checkMask (320 + k)) = true := by decide
private lemma chk6 : (List.range 64).all (fun k => checkMask (384 + k)) = true := by decide
private lemma chk7 : (List.range 64).all (fun k => checkMask (448 + k)) = true := by decide

private lemma checkMask_all (m : ℕ) (hm : m < 512) : checkMask m = true := by
  by_cases h0 : m < 64
  · exact List.all_eq_true.mp chk0 m (List.mem_range.mpr h0)
  by_cases h1 : m < 128
  · simpa [show 64 + (m - 64) = m by omega] using List.all_eq_true.mp chk1 (m - 64) (List.mem_range.mpr (by omega))
  by_cases h2 : m < 192
  · simpa [show 128 + (m - 128) = m by omega] using List.all_eq_true.mp chk2 (m - 128) (List.mem_range.mpr (by omega))
  by_cases h3 : m < 256
  · simpa [show 192 + (m - 192) = m by omega] using List.all_eq_true.mp chk3 (m - 192) (List.mem_range.mpr (by omega))
  by_cases h4 : m < 320
  · simpa [show 256 + (m - 256) = m by omega] using List.all_eq_true.mp chk4 (m - 256) (List.mem_range.mpr (by omega))
  by_cases h5 : m < 384
  · simpa [show 320 + (m - 320) = m by omega] using List.all_eq_true.mp chk5 (m - 320) (List.mem_range.mpr (by omega))
  by_cases h6 : m < 448
  · simpa [show 384 + (m - 384) = m by omega] using List.all_eq_true.mp chk6 (m - 384) (List.mem_range.mpr (by omega))
  · simpa [show 448 + (m - 448) = m by omega] using List.all_eq_true.mp chk7 (m - 448) (List.mem_range.mpr (by omega))

private def witA : Fin 3 → Fin 3 → Bool
  | 0, 0 => true  | 0, 1 => false | 0, 2 => true
  | 1, 0 => true  | 1, 1 => true  | 1, 2 => false
  | 2, 0 => false | 2, 1 => true  | 2, 2 => false

theorem OMA.solution : type_of% @OMA.S_mo_513971.main := by
  constructor
  · intro A
    set m : ℕ := bitPack (flatRows A)
    have hfl : (flatRows A).length = 9 := rfl
    have hlt : m < 512 := by
      have h := bitPack_lt (flatRows A)
      rw [hfl] at h
      exact h
    have hmat : toRows A = matOfMask m := by
      have hb : ∀ (k : ℕ) (hk : k < 9), m.testBit k = (flatRows A)[k]'(by rw [hfl]; exact hk) :=
        fun k hk => testBit_bitPack_lt (flatRows A) k (by rw [hfl]; exact hk)
      simp only [toRows, matOfMask, List.ofFn_succ, List.ofFn_zero,
        hb 0 (by omega), hb 1 (by omega), hb 2 (by omega),
        hb 3 (by omega), hb 4 (by omega), hb 5 (by omega),
        hb 6 (by omega), hb 7 (by omega), hb 8 (by omega)]
      rfl
    have hM0 : IsMat3 (matOfMask m) := ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    have hM3 : IsMat3 (iter3 3 (matOfMask m)) := iter3_isMat3 3 hM0
    unfold Stable
    rw [hmat, show 2 * 3 - 3 = 3 by decide, iter_eq_iter3 3 hM0, colSort_eq_colSort3 hM3]
    have hs : rowSort (iter3 3 (matOfMask m)) = sort3 (iter3 3 (matOfMask m)) := by
      rcases hM3 with ⟨a, b, c, d, e, f, g, h, i, heq⟩
      rw [heq]; exact rowSort_eq_sort3 _ _ _
    rw [hs]
    have hck := checkMask_all m hlt
    unfold checkMask at hck
    exact of_decide_eq_true hck
  · refine ⟨witA, ?_⟩
    intro t ht1 ht2
    have hw : toRows witA = [[true, false, true], [true, true, false], [false, true, false]] := by
      simp [toRows, witA]
    have hW : IsMat3 (toRows witA) := by rw [hw]; exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    interval_cases t
    · intro ⟨_, hcol⟩
      rw [iter_eq_iter3 1 hW, colSort_eq_colSort3 (iter3_isMat3 1 hW), hw] at hcol
      exact absurd hcol (by decide)
    · intro ⟨hrow, _⟩
      rw [iter_eq_iter3 2 hW, hw] at hrow
      have hM2 : IsMat3 (iter3 2 [[true, false, true], [true, true, false], [false, true, false]]) :=
        iter3_isMat3 2 ⟨_, _, _, _, _, _, _, _, _, rfl⟩
      rcases hM2 with ⟨a, b, c, d, e, f, g, h, i, heq⟩
      rw [heq, rowSort_eq_sort3, ← heq] at hrow
      exact absurd hrow (by decide)

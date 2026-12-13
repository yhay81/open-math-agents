import OMAStatements.S_mo_331595
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.P_mo_331595

open OMA.S_mo_331595

-- Part 1 & 2: Degree homogeneity, nilpotency, and Berezin Gaussian reduction

private lemma quadForm_eq_zero_of_card_ne {m : ℕ}
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) {S : Finset (Fin (2 * m))} (hS : S.card ≠ 2) :
    quadForm A S = 0 := by
  unfold quadForm
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  split_ifs with h
  · exfalso
    rcases h with ⟨hij, rfl⟩
    exact hS (Finset.card_pair hij.ne)
  · rfl

private lemma grassmannPow_quadForm_eq_zero_of_card_ne {m : ℕ}
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) (k : ℕ) :
    ∀ S : Finset (Fin (2 * m)), S.card ≠ 2 * k → grassmannPow (quadForm A) k S = 0 := by
  induction k with
  | zero =>
    intro S hS
    simp only [grassmannPow, grassmannOne]
    split_ifs with h
    · exfalso; subst h; simp at hS
    · rfl
  | succ k ih =>
    intro U hU
    simp only [grassmannPow, wedge]
    apply Finset.sum_eq_zero
    intro S _
    apply Finset.sum_eq_zero
    intro T _
    split_ifs with h
    · rcases h with ⟨hdisj, rfl⟩
      by_cases hS : S.card = 2
      · by_cases hT : T.card = 2 * k
        · exfalso
          rw [Finset.card_union_of_disjoint hdisj, hS, hT] at hU
          omega
        · rw [ih T hT, mul_zero]
      · rw [quadForm_eq_zero_of_card_ne A hS, mul_zero, zero_mul]
    · rfl

private lemma quadForm_nilpotent (m : ℕ) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    grassmannPow (quadForm A) (m + 1) = 0 := by
  funext S
  apply grassmannPow_quadForm_eq_zero_of_card_ne A (m + 1) S
  have hle : S.card ≤ 2 * m := by
    calc S.card ≤ (Finset.univ : Finset (Fin (2 * m))).card := Finset.card_le_univ S
      _ = 2 * m := by simp
  omega

private lemma berezin_exp_quadForm (m : ℕ) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    berezin (grassmannExp (quadForm A)) =
      (1 / (Nat.factorial m : ℝ)) * berezin (grassmannPow (quadForm A) m) := by
  unfold berezin grassmannExp
  rw [Finset.sum_eq_single m]
  · intro k hk hkm
    have hklt : k < m := by
      have := Finset.mem_range.mp hk
      omega
    have hcard : (Finset.univ : Finset (Fin (2 * m))).card ≠ 2 * k := by
      simp; omega
    rw [grassmannPow_quadForm_eq_zero_of_card_ne A k Finset.univ hcard, mul_zero]
  · intro hm
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm

-- Part 3: Translation invariance (integration by parts)

private lemma berezin_oddDeriv (n : ℕ) (i : Fin n) (f : Grassmann n) :
    berezin (oddDeriv i f) = 0 := by
  simp [berezin, oddDeriv]

-- Helper for quadForm on a 2-element set {i, j} with i < j

private lemma quadForm_pair {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    {i j : Fin (2 * m)} (hij : i < j) :
    quadForm A {i, j} = A i j := by
  unfold quadForm
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [hij]
    · intro b _ hbj
      split_ifs with h
      · exfalso
        have hmem : b ∈ ({i, j} : Finset (Fin (2 * m))) := by
          rw [h.2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        rcases Finset.mem_insert.mp hmem with rfl | hb
        · exact lt_irrefl _ h.1
        · exact hbj (Finset.mem_singleton.mp hb)
      · rfl
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro a _ hai
    apply Finset.sum_eq_zero
    intro b _
    split_ifs with h
    · exfalso
      have ha : a ∈ ({i, j} : Finset (Fin (2 * m))) := by
        rw [h.2]; exact Finset.mem_insert_self a {b}
      have hb : b ∈ ({i, j} : Finset (Fin (2 * m))) := by
        rw [h.2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact hai rfl
      · have haj : a = j := Finset.mem_singleton.mp ha'
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · rw [haj] at h; exact lt_asymm hij h.1
        · have hbj : b = j := Finset.mem_singleton.mp hb'
          rw [haj, hbj] at h
          exact lt_irrefl _ h.1
    · rfl
  · intro h; exact absurd (Finset.mem_univ i) h

-- Skew-symmetry helpers

private lemma skew_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = -A) (i : Fin n) :
    A i i = 0 := by
  have h := congrFun (congrFun hA i) i
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
  linarith

private lemma skew_off {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = -A) (i j : Fin n) :
    A j i = -A i j := by
  have h := congrFun (congrFun hA i) j
  simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h

-- Part 4: 2 × 2 Pfaffian and determinant

private lemma pfaffian_two (A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ) (hA : A.transpose = -A) :
    berezin (grassmannExp (quadForm A)) = A 0 1 ∧
    (berezin (grassmannExp (quadForm A))) ^ 2 = A.det := by
  have hberez : berezin (grassmannExp (quadForm A)) = A 0 1 := by
    rw [berezin_exp_quadForm 1 A]
    simp only [Nat.factorial, Nat.cast_one, div_one, one_mul, berezin, grassmannPow, wedge]
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    have hstep : ∀ U : Finset (Fin 2),
        (∑ S : Finset (Fin 2), ∑ T : Finset (Fin 2),
          if Disjoint S T ∧ S ∪ T = U then signST S T * quadForm A S * grassmannOne 2 T else 0) =
        quadForm A U := by
      intro U
      rw [Finset.sum_eq_single U]
      · rw [Finset.sum_eq_single ∅]
        · simp [signST, grassmannOne]
        · intro T _ hT
          simp [grassmannOne, hT]
        · intro h; exact absurd (Finset.mem_univ ∅) h
      · intro S _ hSU
        apply Finset.sum_eq_zero
        intro T _
        by_cases hT : T = ∅
        · subst hT; simp [hSU]
        · simp [grassmannOne, hT]
      · intro h; exact absurd (Finset.mem_univ U) h
    rw [hstep Finset.univ, huniv, quadForm_pair A (by decide)]
    norm_num [Nat.factorial]
  refine ⟨hberez, ?_⟩
  rw [hberez, Matrix.det_fin_two]
  have h00 := skew_diag hA 0
  have h11 := skew_diag hA 1
  have h10 := skew_off hA 0 1
  rw [h00, h11, h10]
  ring

-- Part 5: 4 × 4 Pfaffian and determinant

private lemma wedge_quadForm_one_fin4 (A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ)
    (U : Finset (Fin (2 * 2))) :
    wedge (quadForm A) (grassmannOne (2 * 2)) U = quadForm A U := by
  unfold wedge
  rw [Finset.sum_eq_single U]
  · rw [Finset.sum_eq_single ∅]
    · simp [signST, grassmannOne]
    · intro T _ hT
      simp [grassmannOne, hT]
    · intro h; exact absurd (Finset.mem_univ ∅) h
  · intro S _ hSU
    apply Finset.sum_eq_zero
    intro T _
    by_cases hT : T = ∅
    · subst hT; simp [hSU]
    · simp [grassmannOne, hT]
  · intro h; exact absurd (Finset.mem_univ U) h

private lemma berezin_quadForm_sq_fin4 (A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ) :
    berezin (grassmannPow (quadForm A) 2) =
      2 * (A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2) := by
  have hpow : grassmannPow (quadForm A) 2 = wedge (quadForm A) (quadForm A) := by
    have h1 : grassmannPow (quadForm A) 1 = quadForm A := by
      funext U; exact wedge_quadForm_one_fin4 A U
    change wedge (quadForm A) (grassmannPow (quadForm A) 1) = wedge (quadForm A) (quadForm A)
    rw [h1]
  rw [hpow, berezin, wedge]
  have hinner : ∀ S : Finset (Fin (2 * 2)),
      (∑ T : Finset (Fin (2 * 2)),
        if Disjoint S T ∧ S ∪ T = Finset.univ then signST S T * quadForm A S * quadForm A T else 0) =
      signST S Sᶜ * quadForm A S * quadForm A Sᶜ := by
    intro S
    rw [Finset.sum_eq_single Sᶜ]
    · simp [disjoint_compl_right]
    · intro T _ hT
      split_ifs with h
      · exfalso
        have : T = Sᶜ := by
          ext x
          simp only [Finset.mem_compl]
          constructor
          · intro hxT hxS
            exact Finset.disjoint_left.mp h.1 hxS hxT
          · intro hxS
            have hxU : x ∈ S ∪ T := by rw [h.2]; exact Finset.mem_univ x
            exact (Finset.mem_union.mp hxU).resolve_left hxS
        exact hT this
      · rfl
    · intro h; exact absurd (Finset.mem_univ Sᶜ) h
  simp_rw [hinner]
  let pairs : Finset (Finset (Fin (2 * 2))) := {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}}
  have hsum : (∑ S : Finset (Fin (2 * 2)), signST S Sᶜ * quadForm A S * quadForm A Sᶜ) =
      ∑ S ∈ pairs, signST S Sᶜ * quadForm A S * quadForm A Sᶜ := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro S _ hS
    have hcard : S.card ≠ 2 := by
      intro hc
      have hmem : S ∈ pairs := by
        revert S hc
        decide
      exact hS hmem
    rw [quadForm_eq_zero_of_card_ne A hcard, mul_zero, zero_mul]
  rw [hsum]
  have h01c : ({0, 1} : Finset (Fin (2 * 2)))ᶜ = {2, 3} := by decide
  have h02c : ({0, 2} : Finset (Fin (2 * 2)))ᶜ = {1, 3} := by decide
  have h03c : ({0, 3} : Finset (Fin (2 * 2)))ᶜ = {1, 2} := by decide
  have h12c : ({1, 2} : Finset (Fin (2 * 2)))ᶜ = {0, 3} := by decide
  have h13c : ({1, 3} : Finset (Fin (2 * 2)))ᶜ = {0, 2} := by decide
  have h23c : ({2, 3} : Finset (Fin (2 * 2)))ᶜ = {0, 1} := by decide
  have hs01 : signST ({0, 1} : Finset (Fin (2 * 2))) {2, 3} = 1 := by unfold signST; norm_num [show ((({0, 1} : Finset (Fin (2 * 2))) ×ˢ {2, 3}).filter (fun p => p.2 < p.1)).card = 0 by decide]
  have hs02 : signST ({0, 2} : Finset (Fin (2 * 2))) {1, 3} = -1 := by unfold signST; norm_num [show ((({0, 2} : Finset (Fin (2 * 2))) ×ˢ {1, 3}).filter (fun p => p.2 < p.1)).card = 1 by decide]
  have hs03 : signST ({0, 3} : Finset (Fin (2 * 2))) {1, 2} = 1 := by unfold signST; norm_num [show ((({0, 3} : Finset (Fin (2 * 2))) ×ˢ {1, 2}).filter (fun p => p.2 < p.1)).card = 2 by decide]
  have hs12 : signST ({1, 2} : Finset (Fin (2 * 2))) {0, 3} = 1 := by unfold signST; norm_num [show ((({1, 2} : Finset (Fin (2 * 2))) ×ˢ {0, 3}).filter (fun p => p.2 < p.1)).card = 2 by decide]
  have hs13 : signST ({1, 3} : Finset (Fin (2 * 2))) {0, 2} = -1 := by unfold signST; norm_num [show ((({1, 3} : Finset (Fin (2 * 2))) ×ˢ {0, 2}).filter (fun p => p.2 < p.1)).card = 3 by decide]
  have hs23 : signST ({2, 3} : Finset (Fin (2 * 2))) {0, 1} = 1 := by unfold signST; norm_num [show ((({2, 3} : Finset (Fin (2 * 2))) ×ˢ {0, 1}).filter (fun p => p.2 < p.1)).card = 4 by decide]
  simp only [pairs, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
    Finset.mem_singleton, show ({0, 1} : Finset (Fin (2 * 2))) ≠ {0, 2} by decide,
    show ({0, 1} : Finset (Fin (2 * 2))) ≠ {0, 3} by decide,
    show ({0, 1} : Finset (Fin (2 * 2))) ≠ {1, 2} by decide,
    show ({0, 1} : Finset (Fin (2 * 2))) ≠ {1, 3} by decide,
    show ({0, 1} : Finset (Fin (2 * 2))) ≠ {2, 3} by decide,
    show ({0, 2} : Finset (Fin (2 * 2))) ≠ {0, 3} by decide,
    show ({0, 2} : Finset (Fin (2 * 2))) ≠ {1, 2} by decide,
    show ({0, 2} : Finset (Fin (2 * 2))) ≠ {1, 3} by decide,
    show ({0, 2} : Finset (Fin (2 * 2))) ≠ {2, 3} by decide,
    show ({0, 3} : Finset (Fin (2 * 2))) ≠ {1, 2} by decide,
    show ({0, 3} : Finset (Fin (2 * 2))) ≠ {1, 3} by decide,
    show ({0, 3} : Finset (Fin (2 * 2))) ≠ {2, 3} by decide,
    show ({1, 2} : Finset (Fin (2 * 2))) ≠ {1, 3} by decide,
    show ({1, 2} : Finset (Fin (2 * 2))) ≠ {2, 3} by decide,
    show ({1, 3} : Finset (Fin (2 * 2))) ≠ {2, 3} by decide,
    or_self, not_false_eq_true]
  rw [h01c, h02c, h03c, h12c, h13c, h23c, hs01, hs02, hs03, hs12, hs13, hs23,
    quadForm_pair A (by decide : (0 : Fin (2 * 2)) < 1),
    quadForm_pair A (by decide : (0 : Fin (2 * 2)) < 2),
    quadForm_pair A (by decide : (0 : Fin (2 * 2)) < 3),
    quadForm_pair A (by decide : (1 : Fin (2 * 2)) < 2),
    quadForm_pair A (by decide : (1 : Fin (2 * 2)) < 3),
    quadForm_pair A (by decide : (2 : Fin (2 * 2)) < 3)]
  ring

private lemma pfaffian_four (A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ) (hA : A.transpose = -A) :
    berezin (grassmannExp (quadForm A)) =
      A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2 ∧
    (berezin (grassmannExp (quadForm A))) ^ 2 = A.det := by
  have hberez : berezin (grassmannExp (quadForm A)) =
      A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2 := by
    rw [berezin_exp_quadForm 2 A, berezin_quadForm_sq_fin4 A]
    norm_num [Nat.factorial]
    ring
  refine ⟨hberez, ?_⟩
  rw [hberez, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove_zero, Fin.isValue]
  have hd0 := skew_diag hA 0
  have hd1 := skew_diag hA 1
  have hd2 := skew_diag hA 2
  have hd3 := skew_diag hA 3
  have h10 := skew_off hA 0 1
  have h20 := skew_off hA 0 2
  have h30 := skew_off hA 0 3
  have h21 := skew_off hA 1 2
  have h31 := skew_off hA 1 3
  have h32 := skew_off hA 2 3
  simp only [Fin.succAbove, Fin.castSucc_zero, Fin.castSucc_one, Fin.isValue]
  norm_num [Fin.lt_def]
  have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin (2 * 2)) := rfl
  have hc2 : Fin.castSucc (2 : Fin 3) = (2 : Fin (2 * 2)) := rfl
  rw [hs2, hc2, hd0, hd1, hd2, hd3, h10, h20, h30, h21, h31, h32]
  ring

end OMA.P_mo_331595

theorem OMA.solution : type_of% @OMA.S_mo_331595.main := by
  exact ⟨OMA.P_mo_331595.quadForm_nilpotent,
    OMA.P_mo_331595.berezin_exp_quadForm,
    OMA.P_mo_331595.berezin_oddDeriv,
    OMA.P_mo_331595.pfaffian_two,
    OMA.P_mo_331595.pfaffian_four⟩

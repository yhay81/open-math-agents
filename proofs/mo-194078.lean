import OMAStatements.S_mo_194078
import Mathlib

section Helpers

open OMA.S_mo_194078

private def LE6 : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0;
    (-1 / 2), 0, 1, 0, 0, 0;
    0, (-1 / 2), (-2 / 3), 1, 0, 0;
    0, 0, 0, (-6 / 5), 1, 0;
    0, 0, 0, 0, (-5 / 4), 1]

private def DE6 : Fin 6 → ℚ := ![2, 2, (3 / 2), (5 / 6), (4 / 5), (3 / 4)]

private def invE6 : Matrix (Fin 6) (Fin 6) ℚ :=
  !![(4 / 3), 1, (5 / 3), 2, (4 / 3), (2 / 3);
    1, 2, 2, 3, 2, 1;
    (5 / 3), 2, (10 / 3), 4, (8 / 3), (4 / 3);
    2, 3, 4, 6, 4, 2;
    (4 / 3), 2, (8 / 3), 4, (10 / 3), (5 / 3);
    (2 / 3), 1, (4 / 3), 2, (5 / 3), (4 / 3)]

private def LE7 : Matrix (Fin 7) (Fin 7) ℚ :=
  !![1, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0;
    (-1 / 2), 0, 1, 0, 0, 0, 0;
    0, (-1 / 2), (-2 / 3), 1, 0, 0, 0;
    0, 0, 0, (-6 / 5), 1, 0, 0;
    0, 0, 0, 0, (-5 / 4), 1, 0;
    0, 0, 0, 0, 0, (-4 / 3), 1]

private def DE7 : Fin 7 → ℚ := ![2, 2, (3 / 2), (5 / 6), (4 / 5), (3 / 4), (2 / 3)]

private def invE7 : Matrix (Fin 7) (Fin 7) ℚ :=
  !![2, 2, 3, 4, 3, 2, 1;
    2, (7 / 2), 4, 6, (9 / 2), 3, (3 / 2);
    3, 4, 6, 8, 6, 4, 2;
    4, 6, 8, 12, 9, 6, 3;
    3, (9 / 2), 6, 9, (15 / 2), 5, (5 / 2);
    2, 3, 4, 6, 5, 4, 2;
    1, (3 / 2), 2, 3, (5 / 2), 2, (3 / 2)]

private def LE8 : Matrix (Fin 8) (Fin 8) ℚ :=
  !![1, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0;
    (-1 / 2), 0, 1, 0, 0, 0, 0, 0;
    0, (-1 / 2), (-2 / 3), 1, 0, 0, 0, 0;
    0, 0, 0, (-6 / 5), 1, 0, 0, 0;
    0, 0, 0, 0, (-5 / 4), 1, 0, 0;
    0, 0, 0, 0, 0, (-4 / 3), 1, 0;
    0, 0, 0, 0, 0, 0, (-3 / 2), 1]

private def DE8 : Fin 8 → ℚ := ![2, 2, (3 / 2), (5 / 6), (4 / 5), (3 / 4), (2 / 3), (1 / 2)]

private def invE8 : Matrix (Fin 8) (Fin 8) ℚ :=
  !![4, 5, 7, 10, 8, 6, 4, 2;
    5, 8, 10, 15, 12, 9, 6, 3;
    7, 10, 14, 20, 16, 12, 8, 4;
    10, 15, 20, 30, 24, 18, 12, 6;
    8, 12, 16, 24, 20, 15, 10, 5;
    6, 9, 12, 18, 15, 12, 8, 4;
    4, 6, 8, 12, 10, 8, 6, 3;
    2, 3, 4, 6, 5, 4, 3, 2]

private lemma inv_unique_of_mul_eq_one {n : ℕ} {A M N : Matrix (Fin n) (Fin n) ℚ}
    (h1 : N * A = 1) (h2 : A * M = 1) : M = N := by
  calc M = 1 * M := (Matrix.one_mul M).symm
    _ = (N * A) * M := by rw [h1]
    _ = N * (A * M) := Matrix.mul_assoc N A M
    _ = N * 1 := by rw [h2]
    _ = N := Matrix.mul_one N

private lemma det_eq_of_ldl {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ)
    (L : Matrix (Fin n) (Fin n) ℚ) (D : Fin n → ℚ)
    (hL : L.BlockTriangular OrderDual.toDual) (hdiag : ∀ i, L i i = 1)
    (hfac : C.map (Int.cast : ℤ → ℚ) = L * Matrix.diagonal D * L.transpose)
    (d : ℤ) (hd : (∏ i : Fin n, D i) = (d : ℚ)) : C.det = d := by
  have hcast : (C.det : ℚ) = (C.map (Int.cast : ℤ → ℚ)).det := by
    exact RingHom.map_det (Int.castRingHom ℚ) C
  have hdetL : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL]
    simp [hdiag]
  have hdetC : (C.map (Int.cast : ℤ → ℚ)).det = ∏ i : Fin n, D i := by
    rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetL,
        Matrix.det_diagonal, one_mul, mul_one]
  exact_mod_cast hcast.trans (hdetC.trans hd)

private lemma casimir_ge_min {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (hpos : ∀ i j : Fin n, 0 < M i j)
    (c : Fin n → ℕ) (hc : ∃ i, c i ≠ 0) :
    ∃ i0 : Fin n, c i0 ≠ 0 ∧
      casimir M (singleWt i0) ≤ casimir M c ∧
      (casimir M c = casimir M (singleWt i0) → c = singleWt i0) := by
  obtain ⟨i0, hi0⟩ := hc
  refine ⟨i0, hi0, ?_, ?_⟩
  · have hc0 : (1 : ℚ) ≤ (c i0 : ℚ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi0
    have hdiag : M i0 i0 ≤ ∑ i : Fin n, ∑ j : Fin n, (c i : ℚ) * (c j : ℚ) * M i j := by
      have h1 : M i0 i0 ≤ (c i0 : ℚ) * (c i0 : ℚ) * M i0 i0 := by
        have hM := (hpos i0 i0).le
        have : (1 : ℚ) ≤ (c i0 : ℚ) * (c i0 : ℚ) := by nlinarith
        nlinarith
      calc M i0 i0 ≤ (c i0 : ℚ) * (c i0 : ℚ) * M i0 i0 := h1
        _ ≤ ∑ j : Fin n, (c i0 : ℚ) * (c j : ℚ) * M i0 j :=
          Finset.single_le_sum (fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hpos i0 j).le) (Finset.mem_univ i0)
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, (c i : ℚ) * (c j : ℚ) * M i j :=
          Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hpos i j).le)
            (Finset.mem_univ i0)
    have hlin : (∑ j : Fin n, M i0 j) ≤ ∑ i : Fin n, (c i : ℚ) * ∑ j : Fin n, M i j := by
      have h1 : (∑ j : Fin n, M i0 j) ≤ (c i0 : ℚ) * ∑ j : Fin n, M i0 j := by
        have hS : 0 ≤ ∑ j : Fin n, M i0 j := Finset.sum_nonneg fun j _ => (hpos i0 j).le
        nlinarith
      calc (∑ j : Fin n, M i0 j) ≤ (c i0 : ℚ) * ∑ j : Fin n, M i0 j := h1
        _ ≤ ∑ i : Fin n, (c i : ℚ) * ∑ j : Fin n, M i j :=
          Finset.single_le_sum (fun i _ => mul_nonneg (Nat.cast_nonneg _)
            (Finset.sum_nonneg fun j _ => (hpos i j).le)) (Finset.mem_univ i0)
    unfold casimir singleWt
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    linarith
  · intro heq
    have hc0 : (1 : ℚ) ≤ (c i0 : ℚ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi0
    have hdiag_le : M i0 i0 ≤ ∑ i : Fin n, ∑ j : Fin n, (c i : ℚ) * (c j : ℚ) * M i j := by
      have h1 : M i0 i0 ≤ (c i0 : ℚ) * (c i0 : ℚ) * M i0 i0 := by
        have hM := (hpos i0 i0).le
        have : (1 : ℚ) ≤ (c i0 : ℚ) * (c i0 : ℚ) := by nlinarith
        nlinarith
      calc M i0 i0 ≤ (c i0 : ℚ) * (c i0 : ℚ) * M i0 i0 := h1
        _ ≤ ∑ j : Fin n, (c i0 : ℚ) * (c j : ℚ) * M i0 j :=
          Finset.single_le_sum (fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hpos i0 j).le) (Finset.mem_univ i0)
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, (c i : ℚ) * (c j : ℚ) * M i j :=
          Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hpos i j).le)
            (Finset.mem_univ i0)
    have hlin_le : (∑ j : Fin n, M i0 j) ≤ ∑ i : Fin n, (c i : ℚ) * ∑ j : Fin n, M i j := by
      have h1 : (∑ j : Fin n, M i0 j) ≤ (c i0 : ℚ) * ∑ j : Fin n, M i0 j := by
        have hS : 0 ≤ ∑ j : Fin n, M i0 j := Finset.sum_nonneg fun j _ => (hpos i0 j).le
        nlinarith
      calc (∑ j : Fin n, M i0 j) ≤ (c i0 : ℚ) * ∑ j : Fin n, M i0 j := h1
        _ ≤ ∑ i : Fin n, (c i : ℚ) * ∑ j : Fin n, M i j :=
          Finset.single_le_sum (fun i _ => mul_nonneg (Nat.cast_nonneg _)
            (Finset.sum_nonneg fun j _ => (hpos i j).le)) (Finset.mem_univ i0)
    unfold casimir singleWt at heq
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at heq
    have hlin_eq : ∑ i : Fin n, (c i : ℚ) * ∑ j : Fin n, M i j = ∑ j : Fin n, M i0 j := by
      linarith
    funext k
    unfold singleWt
    by_cases hk : k = i0
    · subst hk; simp only [ite_true]
      by_contra hne
      have hge2 : 2 ≤ c k := by omega
      have hS : 0 < ∑ j : Fin n, M k j :=
        lt_of_lt_of_le (hpos k k) (Finset.single_le_sum (fun j _ => (hpos k j).le) (Finset.mem_univ k))
      have hge : 2 * ∑ j : Fin n, M k j ≤ ∑ i : Fin n, (c i : ℚ) * ∑ j : Fin n, M i j := by
        calc 2 * ∑ j : Fin n, M k j ≤ (c k : ℚ) * ∑ j : Fin n, M k j := by
              have : (2 : ℚ) ≤ (c k : ℚ) := by exact_mod_cast hge2
              nlinarith
          _ ≤ ∑ i : Fin n, (c i : ℚ) * ∑ j : Fin n, M i j :=
              Finset.single_le_sum (fun i _ => mul_nonneg (Nat.cast_nonneg _)
                (Finset.sum_nonneg fun j _ => (hpos i j).le)) (Finset.mem_univ k)
      linarith
    · simp only [hk, ite_false]
      by_contra hne
      have hge1 : 1 ≤ c k := Nat.one_le_iff_ne_zero.mpr hne
      have hSk : 0 < ∑ j : Fin n, M k j :=
        lt_of_lt_of_le (hpos k k) (Finset.single_le_sum (fun j _ => (hpos k j).le) (Finset.mem_univ k))
      have hSi0 : 0 < ∑ j : Fin n, M i0 j :=
        lt_of_lt_of_le (hpos i0 i0) (Finset.single_le_sum (fun j _ => (hpos i0 j).le) (Finset.mem_univ i0))
      have hpair : (c i0 : ℚ) * (∑ j : Fin n, M i0 j) + (c k : ℚ) * (∑ j : Fin n, M k j) ≤
          ∑ i : Fin n, (c i : ℚ) * ∑ j : Fin n, M i j := by
        have hsub : ({i0, k} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (c i : ℚ) * ∑ j : Fin n, M i j)
          hsub fun i _ _ => mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => (hpos i j).le)
        rwa [Finset.sum_pair (Ne.symm hk)] at this
      have hc1 : (1 : ℚ) ≤ (c k : ℚ) := by exact_mod_cast hge1
      nlinarith

private lemma casimir_singleWt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (i0 : Fin n) :
    casimir M (singleWt i0) = M i0 i0 + 2 * ∑ j : Fin n, M i0 j := by
  unfold casimir singleWt
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma invE6_mul_cartanE6 : invE6 * cartanE6.map (Int.cast : ℤ → ℚ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_six, invE6, cartanE6, cartanFromEdges] <;> norm_num

private lemma invE7_mul_cartanE7 : invE7 * cartanE7.map (Int.cast : ℤ → ℚ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_seven, invE7, cartanE7, cartanFromEdges] <;> norm_num

private lemma invE8_mul_cartanE8 : invE8 * cartanE8.map (Int.cast : ℤ → ℚ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_eight, invE8, cartanE8, cartanFromEdges] <;> norm_num

private lemma facE6 : cartanE6.map (Int.cast : ℤ → ℚ) = LE6 * Matrix.diagonal DE6 * LE6.transpose := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.diagonal_apply, Fin.sum_univ_six, LE6, DE6, cartanE6, cartanFromEdges] <;> norm_num

private lemma facE7 : cartanE7.map (Int.cast : ℤ → ℚ) = LE7 * Matrix.diagonal DE7 * LE7.transpose := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.diagonal_apply, Fin.sum_univ_seven, LE7, DE7, cartanE7, cartanFromEdges] <;> norm_num

private lemma facE8 : cartanE8.map (Int.cast : ℤ → ℚ) = LE8 * Matrix.diagonal DE8 * LE8.transpose := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.diagonal_apply, Fin.sum_univ_eight, LE8, DE8, cartanE8, cartanFromEdges] <;> norm_num

private lemma posDef_E6 : isPosDef cartanE6 := by
  intro x hx
  have hsum : (∑ i : Fin 6, ∑ j : Fin 6, x i * (cartanE6 i j : ℚ) * x j) =
      2 * (x 0 + (-1 / 2) * x 2) ^ 2 + 2 * (x 1 + (-1 / 2) * x 3) ^ 2 +
      (3 / 2) * (x 2 + (-2 / 3) * x 3) ^ 2 + (5 / 6) * (x 3 + (-6 / 5) * x 4) ^ 2 +
      (4 / 5) * (x 4 + (-5 / 4) * x 5) ^ 2 + (3 / 4) * (x 5) ^ 2 := by
    simp [Fin.sum_univ_six, cartanE6, cartanFromEdges]; ring
  rw [hsum]; by_contra hle; push Not at hle
  have s0 := sq_nonneg (x 0 + (-1 / 2) * x 2)
  have s1 := sq_nonneg (x 1 + (-1 / 2) * x 3)
  have s2 := sq_nonneg (x 2 + (-2 / 3) * x 3)
  have s3 := sq_nonneg (x 3 + (-6 / 5) * x 4)
  have s4 := sq_nonneg (x 4 + (-5 / 4) * x 5)
  have s5 := sq_nonneg (x 5)
  have h5 : x 5 = 0 := by nlinarith [show (x 5) ^ 2 = 0 by linarith]
  have h4 : x 4 = 0 := by
    have e4 : (x 4 + (-5 / 4) * x 5) ^ 2 = 0 := by linarith
    have := sq_eq_zero_iff.mp e4; linarith
  have h3 : x 3 = 0 := by
    have e3 : (x 3 + (-6 / 5) * x 4) ^ 2 = 0 := by linarith
    have := sq_eq_zero_iff.mp e3; linarith
  have h2 : x 2 = 0 := by
    have e2 : (x 2 + (-2 / 3) * x 3) ^ 2 = 0 := by linarith
    have := sq_eq_zero_iff.mp e2; linarith
  have h1 : x 1 = 0 := by
    have e1 : (x 1 + (-1 / 2) * x 3) ^ 2 = 0 := by linarith
    have := sq_eq_zero_iff.mp e1; linarith
  have h0 : x 0 = 0 := by
    have e0 : (x 0 + (-1 / 2) * x 2) ^ 2 = 0 := by linarith
    have := sq_eq_zero_iff.mp e0; linarith
  apply hx; funext i; fin_cases i <;> assumption

private lemma posDef_E7 : isPosDef cartanE7 := by
  intro x hx
  have hsum : (∑ i : Fin 7, ∑ j : Fin 7, x i * (cartanE7 i j : ℚ) * x j) =
      2 * (x 0 + (-1 / 2) * x 2) ^ 2 + 2 * (x 1 + (-1 / 2) * x 3) ^ 2 +
      (3 / 2) * (x 2 + (-2 / 3) * x 3) ^ 2 + (5 / 6) * (x 3 + (-6 / 5) * x 4) ^ 2 +
      (4 / 5) * (x 4 + (-5 / 4) * x 5) ^ 2 + (3 / 4) * (x 5 + (-4 / 3) * x 6) ^ 2 +
      (2 / 3) * (x 6) ^ 2 := by
    simp [Fin.sum_univ_seven, cartanE7, cartanFromEdges]; ring
  rw [hsum]; by_contra hle; push Not at hle
  have s0 := sq_nonneg (x 0 + (-1 / 2) * x 2)
  have s1 := sq_nonneg (x 1 + (-1 / 2) * x 3)
  have s2 := sq_nonneg (x 2 + (-2 / 3) * x 3)
  have s3 := sq_nonneg (x 3 + (-6 / 5) * x 4)
  have s4 := sq_nonneg (x 4 + (-5 / 4) * x 5)
  have s5 := sq_nonneg (x 5 + (-4 / 3) * x 6)
  have s6 := sq_nonneg (x 6)
  have h6 : x 6 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h5 : x 5 = 0 := by have := sq_eq_zero_iff.mp (show (x 5 + (-4 / 3) * x 6) ^ 2 = 0 by linarith); linarith
  have h4 : x 4 = 0 := by have := sq_eq_zero_iff.mp (show (x 4 + (-5 / 4) * x 5) ^ 2 = 0 by linarith); linarith
  have h3 : x 3 = 0 := by have := sq_eq_zero_iff.mp (show (x 3 + (-6 / 5) * x 4) ^ 2 = 0 by linarith); linarith
  have h2 : x 2 = 0 := by have := sq_eq_zero_iff.mp (show (x 2 + (-2 / 3) * x 3) ^ 2 = 0 by linarith); linarith
  have h1 : x 1 = 0 := by have := sq_eq_zero_iff.mp (show (x 1 + (-1 / 2) * x 3) ^ 2 = 0 by linarith); linarith
  have h0 : x 0 = 0 := by have := sq_eq_zero_iff.mp (show (x 0 + (-1 / 2) * x 2) ^ 2 = 0 by linarith); linarith
  apply hx; funext i; fin_cases i <;> assumption

private lemma posDef_E8 : isPosDef cartanE8 := by
  intro x hx
  have hsum : (∑ i : Fin 8, ∑ j : Fin 8, x i * (cartanE8 i j : ℚ) * x j) =
      2 * (x 0 + (-1 / 2) * x 2) ^ 2 + 2 * (x 1 + (-1 / 2) * x 3) ^ 2 +
      (3 / 2) * (x 2 + (-2 / 3) * x 3) ^ 2 + (5 / 6) * (x 3 + (-6 / 5) * x 4) ^ 2 +
      (4 / 5) * (x 4 + (-5 / 4) * x 5) ^ 2 + (3 / 4) * (x 5 + (-4 / 3) * x 6) ^ 2 +
      (2 / 3) * (x 6 + (-3 / 2) * x 7) ^ 2 + (1 / 2) * (x 7) ^ 2 := by
    simp [Fin.sum_univ_eight, cartanE8, cartanFromEdges]; ring
  rw [hsum]; by_contra hle; push Not at hle
  have s0 := sq_nonneg (x 0 + (-1 / 2) * x 2)
  have s1 := sq_nonneg (x 1 + (-1 / 2) * x 3)
  have s2 := sq_nonneg (x 2 + (-2 / 3) * x 3)
  have s3 := sq_nonneg (x 3 + (-6 / 5) * x 4)
  have s4 := sq_nonneg (x 4 + (-5 / 4) * x 5)
  have s5 := sq_nonneg (x 5 + (-4 / 3) * x 6)
  have s6 := sq_nonneg (x 6 + (-3 / 2) * x 7)
  have s7 := sq_nonneg (x 7)
  have h7 : x 7 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h6 : x 6 = 0 := by have := sq_eq_zero_iff.mp (show (x 6 + (-3 / 2) * x 7) ^ 2 = 0 by linarith); linarith
  have h5 : x 5 = 0 := by have := sq_eq_zero_iff.mp (show (x 5 + (-4 / 3) * x 6) ^ 2 = 0 by linarith); linarith
  have h4 : x 4 = 0 := by have := sq_eq_zero_iff.mp (show (x 4 + (-5 / 4) * x 5) ^ 2 = 0 by linarith); linarith
  have h3 : x 3 = 0 := by have := sq_eq_zero_iff.mp (show (x 3 + (-6 / 5) * x 4) ^ 2 = 0 by linarith); linarith
  have h2 : x 2 = 0 := by have := sq_eq_zero_iff.mp (show (x 2 + (-2 / 3) * x 3) ^ 2 = 0 by linarith); linarith
  have h1 : x 1 = 0 := by have := sq_eq_zero_iff.mp (show (x 1 + (-1 / 2) * x 3) ^ 2 = 0 by linarith); linarith
  have h0 : x 0 = 0 := by have := sq_eq_zero_iff.mp (show (x 0 + (-1 / 2) * x 2) ^ 2 = 0 by linarith); linarith
  apply hx; funext i; fin_cases i <;> assumption

private lemma invE8_pos : ∀ i j : Fin 8, 0 < invE8 i j := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [invE8]

private lemma invE8_row : ∀ i : Fin 8, (∑ j : Fin 8, invE8 i j) = ![46, 68, 91, 135, 110, 84, 57, 29] i := by
  intro i; fin_cases i <;> simp [Fin.sum_univ_eight, invE8] <;> norm_num

private lemma invE8_min_single : ∀ i : Fin 8, (60 : ℚ) ≤ casimir invE8 (singleWt i) ∧
    (casimir invE8 (singleWt i) = 60 → i = 7) := by
  intro i
  rw [casimir_singleWt, invE8_row i]
  fin_cases i
  · exact ⟨by simp [invE8]; norm_num, by simp [invE8]; norm_num⟩
  · exact ⟨by simp [invE8]; norm_num, by simp [invE8]; norm_num⟩
  · exact ⟨by simp [invE8]; norm_num, by simp [invE8]; norm_num⟩
  · exact ⟨by simp [invE8]; norm_num, by simp [invE8]; norm_num⟩
  · exact ⟨by simp [invE8]; norm_num, by simp [invE8]; norm_num⟩
  · exact ⟨by simp [invE8]; norm_num, by simp [invE8]; norm_num⟩
  · exact ⟨by simp [invE8]; norm_num, by simp [invE8]; norm_num⟩
  · exact ⟨by simp [invE8]; norm_num, fun _ => rfl⟩

private lemma rhoNormSq_invE8 :
    rhoNormSq invE8 = (dualCoxeter thetaE8 : ℚ) * (8 * (dualCoxeter thetaE8 + 1) : ℚ) / 12 := by
  unfold rhoNormSq
  simp_rw [invE8_row]
  simp [dualCoxeter, Fin.sum_univ_eight, thetaE8]
  norm_num

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_194078.main := by
  open OMA.S_mo_194078 in
  refine ⟨?_, ?_, ?_, posDef_E6, posDef_E7, posDef_E8, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [cartanE6, cartanFromEdges]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [cartanE7, cartanFromEdges]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [cartanE8, cartanFromEdges]
  · exact det_eq_of_ldl cartanE6 LE6 DE6
      (fun i j hij => by fin_cases i <;> fin_cases j <;> simp [LE6] at hij ⊢ <;> exact absurd hij (by decide))
      (fun i => by fin_cases i <;> simp [LE6]) facE6 3
      (by simp [Fin.prod_univ_six, DE6]; norm_num)
  · exact det_eq_of_ldl cartanE7 LE7 DE7
      (fun i j hij => by fin_cases i <;> fin_cases j <;> simp [LE7] at hij ⊢ <;> exact absurd hij (by decide))
      (fun i => by fin_cases i <;> simp [LE7]) facE7 2
      (by simp [Fin.prod_univ_seven, DE7]; norm_num)
  · exact det_eq_of_ldl cartanE8 LE8 DE8
      (fun i j hij => by fin_cases i <;> fin_cases j <;> simp [LE8] at hij ⊢ <;> exact absurd hij (by decide))
      (fun i => by fin_cases i <;> simp [LE8]) facE8 1
      (by simp [Fin.prod_univ_eight, DE8]; norm_num)
  · funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, cartanE6, cartanFromEdges, thetaE6]
  · funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_seven, cartanE7, cartanFromEdges, thetaE7]
  · funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, cartanE8, cartanFromEdges, thetaE8]
  · simp [rootNormSq, Fin.sum_univ_six, cartanE6, cartanFromEdges, thetaE6]
  · simp [rootNormSq, Fin.sum_univ_seven, cartanE7, cartanFromEdges, thetaE7]
  · simp [rootNormSq, Fin.sum_univ_eight, cartanE8, cartanFromEdges, thetaE8]
  · simp [dualCoxeter, Fin.sum_univ_six, thetaE6]
  · simp [dualCoxeter, Fin.sum_univ_seven, thetaE7]
  · simp [dualCoxeter, Fin.sum_univ_eight, thetaE8]
  · intro M6 hM6
    have hM : M6 = invE6 := inv_unique_of_mul_eq_one invE6_mul_cartanE6 hM6
    subst hM
    have hpos : ∀ i j : Fin 6, 0 < invE6 i j := fun i j => by
      fin_cases i <;> fin_cases j <;> simp [invE6] <;> norm_num
    have hc0 : casimir invE6 (singleWt 0) = 52 / 3 := by
      rw [casimir_singleWt]; simp [Fin.sum_univ_six, invE6]; norm_num
    have hc5 : casimir invE6 (singleWt 5) = 52 / 3 := by
      rw [casimir_singleWt]; simp [Fin.sum_univ_six, invE6]; norm_num
    have hmin_single : ∀ i : Fin 6, (52 : ℚ) / 3 ≤ casimir invE6 (singleWt i) ∧
        (casimir invE6 (singleWt i) = 52 / 3 → i = 0 ∨ i = 5) := fun i => by
      rw [casimir_singleWt]; fin_cases i <;> simp [Fin.sum_univ_six, invE6] <;> norm_num
    refine ⟨?_, hc0, hc5, ?_, ?_⟩
    · simp [rhoNormSq, dualCoxeter, Fin.sum_univ_six, invE6, thetaE6]; norm_num
    · intro c hc
      obtain ⟨i0, _, hle, heq⟩ := casimir_ge_min invE6 hpos c hc
      refine ⟨(hmin_single i0).1.trans hle, ⟨?_, ?_⟩⟩
      · intro h
        have hi0_eq : casimir invE6 (singleWt i0) = 52 / 3 :=
          le_antisymm (hle.trans_eq h) (hmin_single i0).1
        have hceq := heq (h.trans hi0_eq.symm)
        rcases (hmin_single i0).2 hi0_eq with rfl | rfl
        · exact Or.inl hceq
        · exact Or.inr hceq
      · rintro (rfl | rfl)
        · exact hc0
        · exact hc5
    · intro κ; rw [hc0]; constructor <;> intro h
      · have h' : (52 : ℚ) < -6 * (κ : ℚ) := by linarith
        have hi : (52 : ℤ) < -6 * κ := by exact_mod_cast h'
        omega
      · have hi : (52 : ℤ) < -6 * κ := by omega
        have h' : (52 : ℚ) < -6 * (κ : ℚ) := by exact_mod_cast hi
        linarith
  · intro M7 hM7
    have hM : M7 = invE7 := inv_unique_of_mul_eq_one invE7_mul_cartanE7 hM7
    subst hM
    have hpos : ∀ i j : Fin 7, 0 < invE7 i j := fun i j => by
      fin_cases i <;> fin_cases j <;> simp [invE7] <;> norm_num
    have hc6 : casimir invE7 (singleWt 6) = 57 / 2 := by
      rw [casimir_singleWt]; simp [Fin.sum_univ_seven, invE7]; norm_num
    have hmin_single : ∀ i : Fin 7, (57 : ℚ) / 2 ≤ casimir invE7 (singleWt i) ∧
        (casimir invE7 (singleWt i) = 57 / 2 → i = 6) := fun i => by
      rw [casimir_singleWt]; fin_cases i <;> simp [Fin.sum_univ_seven, invE7] <;> norm_num
    refine ⟨?_, hc6, ?_, ?_⟩
    · simp [rhoNormSq, dualCoxeter, Fin.sum_univ_seven, invE7, thetaE7]; norm_num
    · intro c hc
      obtain ⟨i0, _, hle, heq⟩ := casimir_ge_min invE7 hpos c hc
      refine ⟨(hmin_single i0).1.trans hle, ⟨?_, ?_⟩⟩
      · intro h
        have hi0_eq : casimir invE7 (singleWt i0) = 57 / 2 :=
          le_antisymm (hle.trans_eq h) (hmin_single i0).1
        have hceq := heq (h.trans hi0_eq.symm)
        rw [(hmin_single i0).2 hi0_eq] at hceq
        exact hceq
      · rintro rfl; exact hc6
    · intro κ; rw [hc6]; constructor <;> intro h
      · have h' : (57 : ℚ) < -4 * (κ : ℚ) := by linarith
        have hi : (57 : ℤ) < -4 * κ := by exact_mod_cast h'
        omega
      · have hi : (57 : ℤ) < -4 * κ := by omega
        have h' : (57 : ℚ) < -4 * (κ : ℚ) := by exact_mod_cast hi
        linarith
  · intro M8 hM8
    have hM : M8 = invE8 := inv_unique_of_mul_eq_one invE8_mul_cartanE8 hM8
    subst hM
    have hpos : ∀ i j : Fin 8, 0 < invE8 i j := invE8_pos
    have hrow : ∀ i : Fin 8, (∑ j : Fin 8, invE8 i j) = ![46, 68, 91, 135, 110, 84, 57, 29] i := invE8_row
    have hc7 : casimir invE8 (singleWt 7) = 60 := by
      rw [casimir_singleWt, hrow 7]; simp [invE8]; norm_num
    have hmin_single : ∀ i : Fin 8, (60 : ℚ) ≤ casimir invE8 (singleWt i) ∧
        (casimir invE8 (singleWt i) = 60 → i = 7) := invE8_min_single
    refine ⟨rhoNormSq_invE8, hc7, ?_, ?_, ?_, ?_⟩
    · intro c hc
      obtain ⟨i0, _, hle, heq⟩ := casimir_ge_min invE8 hpos c hc
      refine ⟨(hmin_single i0).1.trans hle, ⟨?_, ?_⟩⟩
      · intro h
        have hi0_eq : casimir invE8 (singleWt i0) = 60 :=
          le_antisymm (hle.trans_eq h) (hmin_single i0).1
        have hceq := heq (h.trans hi0_eq.symm)
        rw [(hmin_single i0).2 hi0_eq] at hceq
        exact hceq
      · rintro rfl; exact hc7
    · intro κ; rw [hc7]; constructor <;> intro h
      · have hi : (60 : ℤ) < -2 * κ := by exact_mod_cast h
        omega
      · have hi : (60 : ℤ) < -2 * κ := by omega
        have h' : (60 : ℚ) < -2 * (κ : ℚ) := by exact_mod_cast hi
        linarith
    · simp [dualCoxeter, Fin.sum_univ_eight, thetaE8]; norm_num
    · rw [hc7]; norm_num
  · intro ℓ hℓ; simp [dualCoxeter, Fin.sum_univ_six, thetaE6]; omega
  · intro ℓ hℓ; simp [dualCoxeter, Fin.sum_univ_seven, thetaE7]; omega
  · intro ℓ hℓ; simp [dualCoxeter, Fin.sum_univ_eight, thetaE8]; omega

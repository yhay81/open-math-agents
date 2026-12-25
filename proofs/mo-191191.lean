import OMAStatements.S_mo_191191
import Mathlib

open OMA.S_mo_191191

theorem OMA.solution : type_of% @OMA.S_mo_191191.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro m n A S x y hNSP hx hAx hyx
    have hsub_ne : y - x ≠ 0 := sub_ne_zero.mpr hyx
    have hsub_ker : A.mulVec (y - x) = 0 := by
      rw [Matrix.mulVec_sub, hAx, sub_self]
    have hnsp := hNSP (y - x) hsub_ne hsub_ker
    have hx_split : (∑ i : Fin n, |x i|) = (∑ i ∈ S, |x i|) + (∑ i ∈ Sᶜ, |x i|) :=
      (Finset.sum_add_sum_compl S (fun i => |x i|)).symm
    have hy_split : (∑ i : Fin n, |y i|) = (∑ i ∈ S, |y i|) + (∑ i ∈ Sᶜ, |y i|) :=
      (Finset.sum_add_sum_compl S (fun i => |y i|)).symm
    have hx_compl : ∑ i ∈ Sᶜ, |x i| = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [hx i (Finset.mem_compl.mp hi), abs_zero]
    have hcompl_eq : ∑ i ∈ Sᶜ, |y i| = ∑ i ∈ Sᶜ, |(y - x) i| :=
      Finset.sum_congr rfl fun i hi => by
        simp [hx i (Finset.mem_compl.mp hi)]
    have hS_le : ∑ i ∈ S, |x i| ≤ (∑ i ∈ S, |y i|) + (∑ i ∈ S, |(y - x) i|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have htri : |y i + (-(y i - x i))| ≤ |y i| + |-(y i - x i)| := abs_add_le _ _
      have heq1 : y i + (-(y i - x i)) = x i := by ring
      rw [heq1, abs_neg] at htri
      simpa [Pi.sub_apply] using htri
    linarith
  · intro m n A S μ v hμ hdiag hcoh hv
    have hquad : ∑ j : Fin m, (A.mulVec v j) ^ 2 =
        ∑ i : Fin n, ∑ k : Fin n, v i * (A.transpose * A) i k * v k := by
      calc ∑ j : Fin m, (A.mulVec v j) ^ 2
          = ∑ j : Fin m, (∑ i : Fin n, A j i * v i) * (∑ k : Fin n, A j k * v k) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp [Matrix.mulVec, dotProduct, sq]
        _ = ∑ j : Fin m, ∑ i : Fin n, ∑ k : Fin n, v i * (A j i * A j k) * v k := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ i : Fin n, ∑ j : Fin m, ∑ k : Fin n, v i * (A j i * A j k) * v k :=
              Finset.sum_comm
        _ = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin m, v i * (A j i * A j k) * v k :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i : Fin n, ∑ k : Fin n, v i * (A.transpose * A) i k * v k := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    have hsplit : ∑ i : Fin n, ∑ k : Fin n, v i * (A.transpose * A) i k * v k =
        (∑ i : Fin n, v i ^ 2) +
        ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, v i * (A.transpose * A) i k * v k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase Finset.univ (fun k => v i * (A.transpose * A) i k * v k)
            (Finset.mem_univ i)]
      rw [hdiag i]
      ring
    have hoff_abs :
        |∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, v i * (A.transpose * A) i k * v k| ≤
        ∑ i ∈ S, ∑ k ∈ S.erase i, μ * ((v i ^ 2 + v k ^ 2) / 2) := by
      calc |∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, v i * (A.transpose * A) i k * v k|
          ≤ ∑ i : Fin n, |∑ k ∈ Finset.univ.erase i, v i * (A.transpose * A) i k * v k| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, |v i * (A.transpose * A) i k * v k| :=
              Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ S, ∑ k ∈ S.erase i, |v i * (A.transpose * A) i k * v k| := by
              symm
              calc ∑ i ∈ S, ∑ k ∈ S.erase i, |v i * (A.transpose * A) i k * v k|
                  = ∑ i ∈ S, ∑ k ∈ Finset.univ.erase i, |v i * (A.transpose * A) i k * v k| := by
                      refine Finset.sum_congr rfl fun i _ => ?_
                      refine Finset.sum_subset (Finset.erase_subset_erase i (Finset.subset_univ S)) ?_
                      intro k hk hkS
                      have hne : k ≠ i := (Finset.mem_erase.mp hk).1
                      have hk_not : k ∉ S := fun hm => hkS (Finset.mem_erase.mpr ⟨hne, hm⟩)
                      simp [hv k hk_not]
                _ = ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, |v i * (A.transpose * A) i k * v k| := by
                      refine Finset.sum_subset (Finset.subset_univ S) ?_
                      intro i _ hi
                      refine Finset.sum_eq_zero fun k _ => ?_
                      simp [hv i hi]
        _ ≤ ∑ i ∈ S, ∑ k ∈ S.erase i, μ * ((v i ^ 2 + v k ^ 2) / 2) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k hk => ?_
              have hne : i ≠ k := (Finset.mem_erase.mp hk).1.symm
              have hg : |(A.transpose * A) i k| ≤ μ := hcoh i k hne
              have ham : |v i| * |v k| ≤ (v i ^ 2 + v k ^ 2) / 2 := by
                nlinarith [sq_nonneg (|v i| - |v k|), sq_abs (v i), sq_abs (v k)]
              calc |v i * (A.transpose * A) i k * v k|
                  = |(A.transpose * A) i k| * (|v i| * |v k|) := by
                      rw [abs_mul, abs_mul]; ring
                _ ≤ μ * ((v i ^ 2 + v k ^ 2) / 2) :=
                      mul_le_mul hg ham (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hμ
    have hsum_v : ∑ i ∈ S, v i ^ 2 = ∑ i : Fin n, v i ^ 2 := by
      refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
      simp [hv i hi]
    have hpair_eval : ∑ i ∈ S, ∑ k ∈ S.erase i, (v i ^ 2 + v k ^ 2) / 2 =
        ((S.card : ℝ) - 1) * ∑ i : Fin n, v i ^ 2 := by
      have h1 : ∑ i ∈ S, ∑ k ∈ S.erase i, v i ^ 2 = ((S.card : ℝ) - 1) * ∑ i ∈ S, v i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi]
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hi⟩
        rw [Nat.cast_sub hpos, Nat.cast_one]
      have h2 : ∑ i ∈ S, ∑ k ∈ S.erase i, v k ^ 2 = ∑ k ∈ S, ∑ i ∈ S.erase k, v k ^ 2 := by
        calc ∑ i ∈ S, ∑ k ∈ S.erase i, v k ^ 2
            = ∑ i ∈ S, ∑ k ∈ S, if k = i then 0 else v k ^ 2 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
                refine Finset.sum_congr ?_ fun _ _ => rfl
                ext k; simp [Finset.mem_erase, Finset.mem_filter, and_comm]
          _ = ∑ k ∈ S, ∑ i ∈ S, if k = i then 0 else v k ^ 2 := Finset.sum_comm
          _ = ∑ k ∈ S, ∑ i ∈ S.erase k, v k ^ 2 := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
                refine Finset.sum_congr ?_ fun _ _ => rfl
                ext i; simp [Finset.mem_erase, Finset.mem_filter, eq_comm, and_comm]
      have h3 : ∑ i ∈ S, ∑ k ∈ S.erase i, (v i ^ 2 + v k ^ 2) / 2 =
          ((∑ i ∈ S, ∑ k ∈ S.erase i, v i ^ 2) + (∑ i ∈ S, ∑ k ∈ S.erase i, v k ^ 2)) / 2 := by
        simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
      rw [h3, h2, h1, hsum_v]; ring
    have hbound :
        |∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, v i * (A.transpose * A) i k * v k| ≤
        ((S.card : ℝ) - 1) * μ * ∑ i : Fin n, v i ^ 2 := by
      calc |∑ i : Fin n, ∑ k ∈ Finset.univ.erase i, v i * (A.transpose * A) i k * v k|
          ≤ ∑ i ∈ S, ∑ k ∈ S.erase i, μ * ((v i ^ 2 + v k ^ 2) / 2) := hoff_abs
        _ = μ * ∑ i ∈ S, ∑ k ∈ S.erase i, (v i ^ 2 + v k ^ 2) / 2 := by
              simp_rw [← Finset.mul_sum]
        _ = ((S.card : ℝ) - 1) * μ * ∑ i : Fin n, v i ^ 2 := by
              rw [hpair_eval]; ring
    rw [hquad, hsplit]
    constructor <;> linarith [(abs_le.mp hbound).1, (abs_le.mp hbound).2]
  · intro n G S μ h hμ hdiag hcoh hsmall hh hhG
    have hpt : ∀ i : Fin n, (1 + μ) * |h i| ≤ μ * ∑ j : Fin n, |h j| := by
      intro i
      have hzero : (∑ j : Fin n, G i j * h j) = 0 := by
        have := congrFun hhG i
        simpa [Matrix.mulVec, dotProduct] using this
      rw [← Finset.add_sum_erase Finset.univ (fun j => G i j * h j) (Finset.mem_univ i),
          hdiag i, one_mul] at hzero
      have hhi : h i = -∑ j ∈ Finset.univ.erase i, G i j * h j := by linarith
      have habs : |h i| ≤ μ * ∑ j ∈ Finset.univ.erase i, |h j| := by
        calc |h i|
            = |∑ j ∈ Finset.univ.erase i, G i j * h j| := by rw [hhi, abs_neg]
          _ ≤ ∑ j ∈ Finset.univ.erase i, |G i j * h j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.univ.erase i, μ * |h j| := by
                refine Finset.sum_le_sum fun j hj => ?_
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_right (hcoh i j (Finset.mem_erase.mp hj).1.symm)
                  (abs_nonneg _)
          _ = μ * ∑ j ∈ Finset.univ.erase i, |h j| := (Finset.mul_sum _ _ _).symm
      have hsplit_j : |h i| + ∑ j ∈ Finset.univ.erase i, |h j| = ∑ j : Fin n, |h j| :=
        Finset.add_sum_erase Finset.univ (fun j => |h j|) (Finset.mem_univ i)
      nlinarith
    have hsum_S : (1 + μ) * ∑ i ∈ S, |h i| ≤ (S.card : ℝ) * μ * ∑ j : Fin n, |h j| := by
      calc (1 + μ) * ∑ i ∈ S, |h i|
          = ∑ i ∈ S, (1 + μ) * |h i| := Finset.mul_sum _ _ _
        _ ≤ ∑ _i ∈ S, (μ * ∑ j : Fin n, |h j|) := Finset.sum_le_sum fun i _ => hpt i
        _ = (S.card : ℝ) * μ * ∑ j : Fin n, |h j| := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
    have htot : (∑ i ∈ S, |h i|) + (∑ i ∈ Sᶜ, |h i|) = ∑ j : Fin n, |h j| :=
      Finset.sum_add_sum_compl S (fun j => |h j|)
    have hpos_tot : 0 < ∑ j : Fin n, |h j| := by
      have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, h i₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hh (funext hall)
      exact lt_of_lt_of_le (abs_pos.mpr hi₀)
        (Finset.single_le_sum (fun j _ => abs_nonneg (h j)) (Finset.mem_univ i₀))
    set A : ℝ := ∑ i ∈ S, |h i|
    set B : ℝ := ∑ i ∈ Sᶜ, |h i|
    have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hkey : (1 - ((S.card : ℝ) - 1) * μ) * A ≤ (S.card : ℝ) * μ * B := by
      nlinarith
    have hc_pos : 0 < 1 - ((S.card : ℝ) - 1) * μ := by
      have hs_nn : 0 ≤ (S.card : ℝ) * μ := mul_nonneg (Nat.cast_nonneg _) hμ
      linarith
    have hB_pos : 0 < B := by
      by_contra hB0
      have hBeq : B = 0 := le_antisymm (not_lt.mp hB0) hB_nn
      have hA_pos : 0 < A := by linarith
      have : (1 - ((S.card : ℝ) - 1) * μ) * A ≤ 0 := by nlinarith
      nlinarith
    have hlt : (S.card : ℝ) * μ < 1 - ((S.card : ℝ) - 1) * μ := by linarith
    have hmul_lt : (S.card : ℝ) * μ * B < (1 - ((S.card : ℝ) - 1) * μ) * B :=
      mul_lt_mul_of_pos_right hlt hB_pos
    nlinarith

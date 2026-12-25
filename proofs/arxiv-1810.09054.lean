import OMAStatements.S_arxiv_1810_09054
import Mathlib

open OMA.S_arxiv_1810_09054

private lemma q_sub_inv_ne_zero {q : ℂ} {l : ℕ} (hq : q ≠ 0) (hord : orderOf (q ^ 2) = l)
    (hl : 2 ≤ l) : q - q⁻¹ ≠ 0 := by
  intro h
  have h1 : q = q⁻¹ := sub_eq_zero.mp h
  have hq2 : q ^ 2 = 1 := by
    calc q ^ 2 = q * q := sq q
      _ = q * q⁻¹ := by rw [← h1]
      _ = 1 := mul_inv_cancel₀ hq
  have := orderOf_eq_one_iff.mpr hq2
  omega

private lemma qn_eq_zero_iff {q : ℂ} {l : ℕ} (hq : q ≠ 0) (hord : orderOf (q ^ 2) = l)
    (hl : 2 ≤ l) (n : ℤ) : qn q n = 0 ↔ (l : ℤ) ∣ n := by
  have hd : q - q⁻¹ ≠ 0 := q_sub_inv_ne_zero hq hord hl
  simp only [qn, div_eq_zero_iff, hd, or_false, sub_eq_zero]
  have heq : q ^ n = q ^ (-n) ↔ (q ^ 2) ^ n = 1 := by
    have hmul : q ^ (-n) ≠ 0 := zpow_ne_zero _ hq
    constructor
    · intro h
      calc (q ^ 2) ^ n = q ^ (2 * n) := by rw [← zpow_natCast, ← zpow_mul]; norm_cast
        _ = q ^ (n + n) := by congr 1; ring
        _ = q ^ n * q ^ n := zpow_add₀ hq n n
        _ = q ^ n * q ^ (-n) := by rw [← h]
        _ = 1 := by rw [← zpow_add₀ hq, add_neg_cancel, zpow_zero]
    · intro h
      have h2 : q ^ n * q ^ n = 1 := by
        calc q ^ n * q ^ n = q ^ (n + n) := (zpow_add₀ hq n n).symm
          _ = q ^ (2 * n) := by congr 1; ring
          _ = (q ^ 2) ^ n := by rw [← zpow_natCast, ← zpow_mul]; norm_cast
          _ = 1 := h
      calc q ^ n = q ^ n * 1 := (mul_one _).symm
        _ = q ^ n * (q ^ n * q ^ (-n)) := by rw [← zpow_add₀ hq, add_neg_cancel, zpow_zero]
        _ = (q ^ n * q ^ n) * q ^ (-n) := by ring
        _ = q ^ (-n) := by rw [h2, one_mul]
  rw [heq, ← hord]
  let u : ℂˣ := Units.mk0 (q ^ 2) (pow_ne_zero 2 hq)
  have hu : orderOf u = orderOf (q ^ 2) := by
    have := orderOf_units (y := u)
    simpa [u] using this.symm
  rw [← hu]
  have h1 : (q ^ 2) ^ n = 1 ↔ u ^ n = 1 := by
    rw [Units.ext_iff, Units.val_zpow_eq_zpow_val, Units.val_one]
    exact Iff.rfl
  rw [h1]
  exact (@orderOf_dvd_iff_zpow_eq_one ℂˣ _ u n).symm

private lemma gb_eq_zero_of_lt (q : ℂ) {k n : ℕ} (h : k < n) : gb q k n = 0 := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ m => rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ m =>
      simp only [gb, ih (by omega : k < m + 1), ih (by omega : k < m), mul_zero, add_zero]

private lemma gb_self (q : ℂ) (k : ℕ) : gb q k k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [gb, gb_eq_zero_of_lt q (Nat.lt_succ_self k), mul_zero, zero_add, ih,
      sub_self, zpow_zero, one_mul]

private lemma qn_add_id {q : ℂ} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (a b : ℤ) :
    q ^ b * qn q a + q ^ (-a) * qn q b = qn q (a + b) := by
  simp only [qn]
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  congr 1
  calc q ^ b * (q ^ a - q ^ (-a)) + q ^ (-a) * (q ^ b - q ^ (-b))
      = q ^ a * q ^ b - q ^ (-a) * q ^ (-b) := by ring
    _ = q ^ (a + b) - q ^ (-(a + b)) := by
        rw [← zpow_add₀ hq, ← zpow_add₀ hq]; congr 2; ring

private lemma qn_mul_gb_succ {q : ℂ} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (k n : ℕ) :
    qn q ((n : ℤ) + 1) * gb q k (n + 1) = qn q ((k : ℤ) - n) * gb q k n := by
  induction k generalizing n with
  | zero =>
    simp only [gb, mul_zero]
    cases n with
    | zero => simp [qn]
    | succ m => simp [gb]
  | succ k ih =>
    have hlhs : qn q ((n : ℤ) + 1) * gb q (k + 1) (n + 1) =
        qn q ((k : ℤ) + 1) * gb q k n := by
      simp only [gb, mul_add]
      have h1 : qn q ((n : ℤ) + 1) * (q ^ ((n : ℤ) + 1) * gb q k (n + 1)) =
          q ^ ((n : ℤ) + 1) * (qn q ((k : ℤ) - n) * gb q k n) := by
        rw [← ih n]; ring
      rw [h1]
      have hadd := qn_add_id hq hqd ((k : ℤ) - n) ((n : ℤ) + 1)
      have hsub : ((k : ℤ) - n) + ((n : ℤ) + 1) = (k : ℤ) + 1 := by ring
      rw [hsub] at hadd
      calc q ^ ((n : ℤ) + 1) * (qn q ((k : ℤ) - n) * gb q k n) +
            qn q ((n : ℤ) + 1) * (q ^ ((n : ℤ) - k) * gb q k n)
          = (q ^ ((n : ℤ) + 1) * qn q ((k : ℤ) - n) + q ^ (-((k : ℤ) - n)) * qn q ((n : ℤ) + 1)) *
              gb q k n := by
              rw [show -((k : ℤ) - n) = (n : ℤ) - k by ring]; ring
        _ = qn q ((k : ℤ) + 1) * gb q k n := by rw [hadd]
    have hrhs : qn q (((k + 1 : ℕ) : ℤ) - n) * gb q (k + 1) n =
        qn q ((k : ℤ) + 1) * gb q k n := by
      cases n with
      | zero => simp [gb]
      | succ m =>
        simp only [gb, mul_add]
        have h1 : qn q (((k + 1 : ℕ) : ℤ) - (m + 1 : ℕ)) * (q ^ ((m : ℤ) - k) * gb q k m) =
            q ^ ((m : ℤ) - k) * (qn q ((m : ℤ) + 1) * gb q k (m + 1)) := by
          rw [show (((k + 1 : ℕ) : ℤ) - (m + 1 : ℕ)) = (k : ℤ) - m by push_cast; ring,
            mul_left_comm, ← ih m]
        rw [h1]
        have hadd := qn_add_id hq hqd ((k : ℤ) - m) ((m : ℤ) + 1)
        have hsub : ((k : ℤ) - m) + ((m : ℤ) + 1) = (k : ℤ) + 1 := by ring
        rw [hsub] at hadd
        calc qn q (((k + 1 : ℕ) : ℤ) - (m + 1 : ℕ)) * (q ^ ((m : ℤ) + 1) * gb q k (m + 1)) +
              q ^ ((m : ℤ) - k) * (qn q ((m : ℤ) + 1) * gb q k (m + 1))
            = (q ^ ((m : ℤ) + 1) * qn q ((k : ℤ) - m) +
                q ^ (-((k : ℤ) - m)) * qn q ((m : ℤ) + 1)) * gb q k (m + 1) := by
                rw [show (((k + 1 : ℕ) : ℤ) - (m + 1 : ℕ)) = (k : ℤ) - m by push_cast; ring,
                  show -((k : ℤ) - m) = (m : ℤ) - k by ring]; ring
          _ = qn q ((k : ℤ) + 1) * gb q k (m + 1) := by rw [hadd]
    rw [hlhs, hrhs]

private lemma gb_pascal_dual {q : ℂ} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (k n : ℕ) :
    gb q (k + 1) (n + 1) = q ^ (-((n : ℤ) + 1)) * gb q k (n + 1) + q ^ ((k : ℤ) - n) * gb q k n := by
  have h1 := qn_mul_gb_succ hq hqd k n
  have hdiff : (q ^ ((n : ℤ) + 1) - q ^ (-((n : ℤ) + 1))) * gb q k (n + 1) =
      (q ^ ((k : ℤ) - n) - q ^ ((n : ℤ) - k)) * gb q k n := by
    have : qn q ((n : ℤ) + 1) * (q - q⁻¹) * gb q k (n + 1) =
        qn q ((k : ℤ) - n) * (q - q⁻¹) * gb q k n := by
      calc qn q ((n : ℤ) + 1) * (q - q⁻¹) * gb q k (n + 1)
          = (q - q⁻¹) * (qn q ((n : ℤ) + 1) * gb q k (n + 1)) := by ring
        _ = (q - q⁻¹) * (qn q ((k : ℤ) - n) * gb q k n) := by rw [h1]
        _ = qn q ((k : ℤ) - n) * (q - q⁻¹) * gb q k n := by ring
    simp only [qn, div_mul_cancel₀ _ hqd, show -((k : ℤ) - n) = (n : ℤ) - k by ring] at this
    exact this
  simp only [gb]
  linear_combination hdiff

private lemma gb_sym {q : ℂ} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (k n : ℕ) (h : n ≤ k) :
    gb q k (k - n) = gb q k n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by omega
    subst this; rfl
  | succ k ih =>
    cases n with
    | zero => simp [gb, gb_self]
    | succ m =>
      by_cases hmk : m = k
      · subst hmk
        simp only [Nat.sub_self, gb, gb_eq_zero_of_lt q (Nat.lt_succ_self m), mul_zero, zero_add,
          sub_self, zpow_zero, one_mul, gb_self]
      · have hmlt : m < k := by omega
        have hksub : k + 1 - (m + 1) = (k - (m + 1)) + 1 := by omega
        rw [hksub, gb]
        have h1 : gb q k (k - (m + 1) + 1) = gb q k m := by
          rw [show k - (m + 1) + 1 = k - m by omega]
          exact ih m (by omega)
        have h2 : gb q k (k - (m + 1)) = gb q k (m + 1) := ih (m + 1) (by omega)
        rw [h1, h2, gb_pascal_dual hq hqd k m]
        have he1 : q ^ (((k - (m + 1) : ℕ) : ℤ) + 1) = q ^ ((k : ℤ) - m) := by
          congr 1; omega
        have he2 : q ^ (((k - (m + 1) : ℕ) : ℤ) - k) = q ^ (-((m : ℤ) + 1)) := by
          congr 1; omega
        rw [he1, he2]; ring

private lemma gb_mul_gb {q : ℂ} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (k n m : ℕ) (h : n + m ≤ k) :
    gb q (n + m) n * gb q k (n + m) = gb q k m * gb q (k - m) n := by
  induction k generalizing n m with
  | zero =>
    have hn : n = 0 := by omega
    have hm : m = 0 := by omega
    subst hn hm; simp [gb]
  | succ k ih =>
    cases n with
    | zero => simp [gb]
    | succ n' =>
      cases m with
      | zero => simp [gb, gb_self, gb_eq_zero_of_lt q (Nat.lt_succ_self n')]
      | succ m' =>
        have hsum : n' + 1 + (m' + 1) = (n' + m' + 1) + 1 := by omega
        have hkm : k + 1 - (m' + 1) = k - m' := by omega
        rw [hkm]
        have hL1 : gb q (n' + 1 + (m' + 1)) (n' + 1) =
            q ^ (-((n' : ℤ) + 1)) * gb q (n' + m' + 1) (n' + 1) +
            q ^ ((m' : ℤ) + 1) * gb q (n' + m' + 1) n' := by
          have := gb_pascal_dual hq hqd (n' + m' + 1) n'
          rw [hsum, this]
          congr 2; push_cast; ring
        have hL2 : gb q (k + 1) (n' + 1 + (m' + 1)) =
            q ^ ((n' : ℤ) + m' + 2) * gb q k (n' + 1 + (m' + 1)) +
            q ^ ((n' : ℤ) + m' + 1 - k) * gb q k (n' + m' + 1) := by
          rw [hsum, gb]
          congr 2 <;> push_cast <;> ring
        by_cases hfull : n' + 1 + (m' + 1) ≤ k
        · have ih1 := ih (n' + 1) (m' + 1) hfull
          have ih2 := ih (n' + 1) m' (by omega)
          have ih3 := ih n' (m' + 1) (by omega)
          rw [show n' + 1 + m' = n' + m' + 1 by omega] at ih2
          rw [show n' + (m' + 1) = n' + m' + 1 by omega] at ih3
          have hR1 : gb q (k + 1) (m' + 1) =
              q ^ ((m' : ℤ) + 1) * gb q k (m' + 1) + q ^ ((m' : ℤ) - k) * gb q k m' := by
            simp [gb]
          have hR2 : gb q (k - m') (n' + 1) =
              q ^ ((n' : ℤ) + 1) * gb q (k - (m' + 1)) (n' + 1) +
              q ^ ((n' : ℤ) - (k - (m' + 1))) * gb q (k - (m' + 1)) n' := by
            have hksub : k - m' = (k - (m' + 1)) + 1 := by omega
            rw [hksub, gb]
            congr 2; congr 1
            rw [Nat.cast_sub (by omega : m' + 1 ≤ k)]; push_cast; ring
          rw [hL2, mul_add, hR1, add_mul, hR2, mul_add]
          rw [show gb q (n' + 1 + (m' + 1)) (n' + 1) *
                (q ^ ((n' : ℤ) + m' + 2) * gb q k (n' + 1 + (m' + 1))) =
                q ^ ((n' : ℤ) + m' + 2) *
                  (gb q (n' + 1 + (m' + 1)) (n' + 1) * gb q k (n' + 1 + (m' + 1))) by ring, ih1]
          rw [hL1, add_mul]
          rw [show q ^ (-((n' : ℤ) + 1)) * gb q (n' + m' + 1) (n' + 1) *
                (q ^ ((n' : ℤ) + m' + 1 - k) * gb q k (n' + m' + 1)) =
                q ^ (-((n' : ℤ) + 1)) * q ^ ((n' : ℤ) + m' + 1 - k) *
                  (gb q (n' + m' + 1) (n' + 1) * gb q k (n' + m' + 1)) by ring, ih2]
          rw [show q ^ ((m' : ℤ) + 1) * gb q (n' + m' + 1) n' *
                (q ^ ((n' : ℤ) + m' + 1 - k) * gb q k (n' + m' + 1)) =
                q ^ ((m' : ℤ) + 1) * q ^ ((n' : ℤ) + m' + 1 - k) *
                  (gb q (n' + m' + 1) n' * gb q k (n' + m' + 1)) by ring, ih3]
          rw [hR2]
          have he1 : q ^ ((n' : ℤ) + m' + 1 - k) * q ^ (-((n' : ℤ) + 1)) = q ^ ((m' : ℤ) - k) := by
            rw [← zpow_add₀ hq]; congr 1; ring
          have he2 : q ^ ((n' : ℤ) + m' + 1 - k) * q ^ ((m' : ℤ) + 1) =
              q ^ ((m' : ℤ) + 1) * q ^ ((n' : ℤ) - (k - (m' + 1))) := by
            rw [← zpow_add₀ hq, ← zpow_add₀ hq]; congr 1; ring
          have he3 : q ^ ((n' : ℤ) + m' + 2) = q ^ ((m' : ℤ) + 1) * q ^ ((n' : ℤ) + 1) := by
            rw [← zpow_add₀ hq]; congr 1; ring
          linear_combination
            (gb q k m' * (q ^ ((n' : ℤ) + 1) * gb q (k - (m' + 1)) (n' + 1) +
              q ^ ((n' : ℤ) - (k - (m' + 1))) * gb q (k - (m' + 1)) n')) * he1 +
            (gb q k (m' + 1) * gb q (k - (m' + 1)) n') * he2 +
            (gb q k (m' + 1) * gb q (k - (m' + 1)) (n' + 1)) * he3
        · have heq : n' + 1 + (m' + 1) = k + 1 := by omega
          rw [heq, gb_self, mul_one, show k - m' = n' + 1 by omega, gb_self, mul_one]
          have hsym := gb_sym hq hqd (k + 1) (m' + 1) (by omega)
          rw [show k + 1 - (m' + 1) = n' + 1 by omega] at hsym
          exact hsym

private lemma gb_one {q : ℂ} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (k : ℕ) : gb q k 1 = qn q k := by
  induction k with
  | zero => simp only [gb, qn, Nat.cast_zero, neg_zero, zpow_zero, sub_self, zero_div]
  | succ k ih =>
    rw [gb, ih, show gb q k 0 = 1 from by cases k <;> rfl, Nat.cast_zero, zero_add, zero_sub]
    have hq1 : qn q 1 = 1 := by rw [qn, zpow_one, zpow_neg_one, div_self hqd]
    have := qn_add_id hq hqd (k : ℤ) 1
    rw [hq1, mul_one, show ((k : ℕ) : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring] at this
    rw [mul_one]
    exact this

private lemma gb_mul_qfact {q : ℂ} (hq : q ≠ 0) (hqd : q - q⁻¹ ≠ 0) (k n : ℕ) :
    gb q k n * ∏ j ∈ Finset.range n, qn q ((n : ℤ) - j) =
      ∏ j ∈ Finset.range n, qn q ((k : ℤ) - j) := by
  induction n with
  | zero => simp [gb]
  | succ n ih =>
    rw [Finset.prod_range_succ', Finset.prod_range_succ']
    have h1 := qn_mul_gb_succ hq hqd k n
    have hshift : ∀ a : ℤ,
        ∏ j ∈ Finset.range n, qn q (a + 1 - ((j + 1 : ℕ) : ℤ)) =
        ∏ j ∈ Finset.range n, qn q (a - j) := fun a =>
      Finset.prod_congr rfl fun j _ => by congr 1; push_cast; ring
    have hL : gb q k (n + 1) * ((∏ j ∈ Finset.range n, qn q (((n + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ))) *
        qn q (((n + 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ))) =
        (qn q ((n : ℤ) + 1) * gb q k (n + 1)) * ∏ j ∈ Finset.range n, qn q ((n : ℤ) - j) := by
      have hp := hshift (n : ℤ)
      simp only [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring, Nat.cast_zero, sub_zero]
      rw [hp]; ring
    rw [hL, h1, mul_assoc, ih]
    have hR : ∏ j ∈ Finset.range n, qn q ((k : ℤ) - ((j + 1 : ℕ) : ℤ)) =
        ∏ j ∈ Finset.range n, qn q (((k : ℤ) - 1) - j) :=
      Finset.prod_congr rfl fun j _ => by congr 1; push_cast; ring
    rw [show qn q ((k : ℤ) - n) * ∏ j ∈ Finset.range n, qn q ((k : ℤ) - j) =
        ∏ j ∈ Finset.range (n + 1), qn q ((k : ℤ) - j) from by
          rw [Finset.prod_range_succ, mul_comm]]
    rw [Finset.prod_range_succ']

private lemma op_apply_v (f : ℕ → M) (k : ℕ) : op f (v k) = f k := by
  simp [op, v]

private lemma op_ext {g₁ g₂ : M →ₗ[ℂ] M} (h : ∀ k : ℕ, g₁ (v k) = g₂ (v k)) : g₁ = g₂ := by
  apply Finsupp.lhom_ext'
  intro k
  apply LinearMap.ext_ring
  exact h k

private lemma prod_has_dvd_l {l n : ℕ} (hl : 0 < l) (hn : l ≤ n) (a : ℤ) :
    ∃ j ∈ Finset.range n, (l : ℤ) ∣ a - j := by
  let r : ℤ := a % l
  have hr0 : 0 ≤ r := Int.emod_nonneg a (by omega)
  have hrl : r < l := Int.emod_lt_of_pos a (by omega)
  refine ⟨r.toNat, Finset.mem_range.mpr (by omega), ?_⟩
  rw [Int.toNat_of_nonneg hr0]
  exact ⟨a / l, by linarith [Int.mul_ediv_add_emod a l]⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_09054.main := by
  intro q l hq hord hl lam
  have hqd : q - q⁻¹ ≠ 0 := q_sub_inv_ne_zero hq hord hl
  have hqn0 : ∀ n : ℤ, qn q n = 0 ↔ (l : ℤ) ∣ n := qn_eq_zero_iff hq hord hl
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: relations of the mixed algebra
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply op_ext; intro k; simp [E, op_apply_v, gb]
    · intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ← ih, F, op_apply_v]
    · apply op_ext; intro k
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, F, K, op_apply_v, map_smul, smul_smul]
      congr 1
      rw [← zpow_add₀ hq]; congr 1; push_cast; ring
    · intro n; apply op_ext; intro k
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, K, E, op_apply_v]
      by_cases hnk : n ≤ k
      · simp only [hnk, ↓reduceIte, map_smul, op_apply_v, smul_smul]
        congr 1
        have h1 : q ^ (lam - 2 * ((k - n : ℕ) : ℤ)) =
            q ^ (lam - 2 * (k : ℤ)) * q ^ (2 * n) := by
          rw [← zpow_natCast, ← zpow_add₀ hq]; congr 1; omega
        rw [h1]; ring
      · simp [hnk, op_apply_v]
    · intro n m; apply op_ext; intro k
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, E, op_apply_v]
      by_cases hmk : m ≤ k
      · simp only [hmk, ↓reduceIte, map_smul, op_apply_v]
        by_cases hnk : n ≤ k - m
        · have hnmk : n + m ≤ k := by omega
          simp only [hnk, hnmk, ↓reduceIte, smul_smul]
          rw [show k - m - n = k - (n + m) by omega]
          congr 1
          have hprod :
              (∏ j ∈ Finset.range m, qn q (lam - k + m - j)) *
              (∏ i ∈ Finset.range n, qn q (lam - (k - m : ℕ) + n - i)) =
              ∏ r ∈ Finset.range (n + m), qn q (lam - k + (n + m : ℕ) - r) := by
            rw [Finset.prod_range_add, mul_comm]
            congr 1
            · refine Finset.prod_congr rfl fun i _ => ?_
              congr 1; omega
            · refine Finset.prod_congr rfl fun j _ => ?_
              congr 1; push_cast; ring
          have hgb := gb_mul_gb hq hqd k n m hnmk
          calc gb q k m * (∏ j ∈ Finset.range m, qn q (lam - k + m - j)) *
                (gb q (k - m) n * ∏ i ∈ Finset.range n, qn q (lam - (k - m : ℕ) + n - i))
              = (gb q k m * gb q (k - m) n) *
                ((∏ j ∈ Finset.range m, qn q (lam - k + m - j)) *
                  ∏ i ∈ Finset.range n, qn q (lam - (k - m : ℕ) + n - i)) := by ring
            _ = (gb q (n + m) n * gb q k (n + m)) *
                ∏ r ∈ Finset.range (n + m), qn q (lam - k + (n + m : ℕ) - r) := by
                rw [hgb, hprod]
            _ = gb q (n + m) n *
                (gb q k (n + m) * ∏ r ∈ Finset.range (n + m), qn q (lam - k + (n + m : ℕ) - r)) := by
                ring
        · have hnmk : ¬ (n + m ≤ k) := by omega
          simp [hnk, hnmk]
      · have hnmk : ¬ (n + m ≤ k) := by omega
        simp [hmk, hnmk]
    · intro n; apply op_ext; intro k
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, F, E, B, op_apply_v, map_smul]
      by_cases hk : k < n
      · have h1 : ¬ (n + 1 ≤ k + 1) := by omega
        have h2 : ¬ (n + 1 ≤ k) := by omega
        have h3 : ¬ (n ≤ k) := by omega
        simp [h1, h2, h3]
      · by_cases hkeq : k = n
        · subst hkeq
          have h2 : ¬ (k + 1 ≤ k) := by omega
          simp only [le_refl, ↓reduceIte, h2, Nat.sub_self, smul_smul, gb_self, one_mul,
            map_zero, sub_zero]
          congr 1
          rw [Finset.prod_range_succ]
          have hp : ∏ j ∈ Finset.range k, qn q (lam - (k + 1 : ℕ) + (k + 1 : ℕ) - j) =
              ∏ j ∈ Finset.range k, qn q (lam - k + k - j) :=
            Finset.prod_congr rfl fun j _ => by congr 1; ring
          rw [hp, mul_comm]
          congr 1
          congr 1; push_cast; ring
        · have hn1 : n + 1 ≤ k := by omega
          have hn2 : n + 1 ≤ k + 1 := by omega
          have hn0 : n ≤ k := by omega
          have hidx : k + 1 - (n + 1) = k - n := by omega
          simp only [hn2, hn1, hn0, ↓reduceIte, smul_smul, hidx]
          rw [map_smul, show op (fun k => v (k + 1)) (v (k - (n + 1))) = v (k - (n + 1) + 1) from
            op_apply_v _ _, show k - (n + 1) + 1 = k - n by omega, ← sub_smul]
          congr 1
          let P := ∏ j ∈ Finset.range n, qn q (lam - k + n - j)
          have hP1 : ∏ j ∈ Finset.range (n + 1), qn q (lam - (k + 1 : ℕ) + (n + 1 : ℕ) - j) =
              P * qn q (lam - k) := by
            rw [Finset.prod_range_succ]
            congr 1
            · exact Finset.prod_congr rfl fun j _ => by congr 1; push_cast; ring
            · congr 1; push_cast; ring
          have hP2 : ∏ j ∈ Finset.range (n + 1), qn q (lam - k + (n + 1 : ℕ) - j) =
              qn q (lam - k + n + 1) * P := by
            rw [Finset.prod_range_succ']
            rw [mul_comm]
            congr 1
            · congr 1; push_cast; ring
            · exact Finset.prod_congr rfl fun j _ => by congr 1; push_cast; ring
          rw [hP1, hP2]
          have hpascal : gb q (k + 1) (n + 1) =
              q ^ ((n : ℤ) + 1) * gb q k (n + 1) + q ^ ((n : ℤ) - k) * gb q k n := rfl
          have hmul_id := qn_mul_gb_succ hq hqd k n
          have hc1 : q ^ ((n : ℤ) + 1) * qn q (lam - k) - qn q (lam - k + n + 1) =
              -(q ^ (-(lam - k)) * qn q ((n : ℤ) + 1)) := by
            have := qn_add_id hq hqd (lam - k) ((n : ℤ) + 1)
            rw [show lam - k + ((n : ℤ) + 1) = lam - k + n + 1 by ring] at this
            linear_combination this
          have hc2 : q ^ ((n : ℤ) - k) * qn q (lam - k) -
              q ^ (-(lam - k)) * qn q ((k : ℤ) - n) = qn q (lam - 2 * k + n) := by
            simp only [qn]
            have hdiv : ∀ x y : ℂ, x / (q - q⁻¹) - y / (q - q⁻¹) = (x - y) / (q - q⁻¹) :=
              fun x y => (sub_div x y _).symm
            rw [mul_div_assoc', mul_div_assoc', hdiv]
            congr 1
            calc q ^ ((n : ℤ) - k) * (q ^ (lam - k) - q ^ (-(lam - k))) -
                  q ^ (-(lam - k)) * (q ^ ((k : ℤ) - n) - q ^ (-((k : ℤ) - n)))
                = q ^ ((n : ℤ) - k) * q ^ (lam - k) -
                  q ^ (-(lam - k)) * q ^ ((k : ℤ) - n) := by
                    rw [show -((k : ℤ) - n) = (n : ℤ) - k by ring]; ring
              _ = q ^ (lam - 2 * k + n) - q ^ (-(lam - 2 * k + n)) := by
                    rw [← zpow_add₀ hq, ← zpow_add₀ hq]; congr 2 <;> ring
          rw [hpascal]
          linear_combination
            P * gb q k (n + 1) * hc1 - P * q ^ (-(lam - k)) * hmul_id + P * gb q k n * hc2
  · -- Part 2: singular vectors
    intro k
    constructor
    · intro hsing
      have h1 := hsing 1 (le_refl 1)
      by_cases hk0 : k = 0
      · left; simp [hk0]
      · have hpos : 1 ≤ k := Nat.pos_of_ne_zero hk0
        simp only [E, op_apply_v, hpos, ↓reduceIte, Finset.range_one, Finset.prod_singleton,
          Nat.cast_one, Nat.cast_zero, sub_zero, gb_one hq hqd] at h1
        have hcoeff : qn q k * qn q (lam - k + 1) = 0 := by
          have := congrArg (fun x : M => x (k - 1)) h1
          simpa [v] using this
        rcases mul_eq_zero.mp hcoeff with hqk | hql
        · left; exact (hqn0 k).mp hqk
        · right; exact (hqn0 _).mp (by simpa [show lam + 1 - k = lam - k + 1 by ring] using hql)
    · intro hdvd_or n hn
      simp only [E, op_apply_v]
      by_cases hnk : n ≤ k
      · rw [if_pos hnk]
        have hz : gb q k n * ∏ j ∈ Finset.range n, qn q (lam - k + n - j) = 0 := by
          rcases hdvd_or with hdvd_k | hdvd_lam
          · by_cases hln : l ≤ n
            · obtain ⟨j, hj, hd⟩ := prod_has_dvd_l (by omega) hln (lam - k + n)
              exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hj ((hqn0 _).mpr hd))
            · have hqfact_ne : ∏ j ∈ Finset.range n, qn q ((n : ℤ) - j) ≠ 0 := by
                refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
                intro hz
                have hd := (hqn0 _).mp hz
                have hjlt : j < n := Finset.mem_range.mp hj
                have hpos : (0 : ℤ) < (n : ℤ) - j := by omega
                have hlt : (n : ℤ) - j < l := by omega
                exact absurd (Int.le_of_dvd hpos hd) (by omega)
              have hprod0 : ∏ j ∈ Finset.range n, qn q ((k : ℤ) - j) = 0 :=
                Finset.prod_eq_zero (f := fun j : ℕ => qn q ((k : ℤ) - (j : ℤ)))
                  (Finset.mem_range.mpr (by omega : 0 < n))
                  ((hqn0 _).mpr (by simpa using hdvd_k))
              have hgb0 : gb q k n = 0 :=
                (mul_eq_zero.mp (by rw [gb_mul_qfact hq hqd k n, hprod0])).resolve_right hqfact_ne
              rw [hgb0, zero_mul]
          · refine mul_eq_zero_of_right _ ?_
            refine Finset.prod_eq_zero (f := fun j : ℕ => qn q (lam - k + n - (j : ℤ)))
              (Finset.mem_range.mpr (by omega : n - 1 < n)) ?_
            refine (hqn0 _).mpr ?_
            rw [show lam - (k : ℤ) + n - ((n - 1 : ℕ) : ℤ) = lam + 1 - k by omega]
            exact hdvd_lam
        rw [hz, zero_smul]
      · rw [if_neg hnk]
  · -- Part 3: largest proper weight-graded submodule
    let r : ℤ := lam % l
    have hr0 : 0 ≤ r := Int.emod_nonneg lam (by omega)
    have hrl : r < l := Int.emod_lt_of_pos lam (by omega)
    let N : Submodule ℂ M :=
      { carrier := {x | ∀ k : ℕ, (k : ℤ) ≤ r → x k = 0}
        zero_mem' := fun _ _ => rfl
        add_mem' := fun ha hb k hk => by simp [ha k hk, hb k hk]
        smul_mem' := fun c x hx k hk => by simp [hx k hk] }
    have hN_sub : IsSub q lam N := by
      refine ⟨?_, ?_, ?_⟩
      · intro x hx k hk
        have hF : F x = ∑ m ∈ x.support, x m • v (m + 1) := by
          conv_lhs => rw [← Finsupp.sum_single x]
          rw [Finsupp.sum, map_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [show Finsupp.single m (x m) = x m • v m by simp [v], map_smul, F, op_apply_v]
        rw [hF, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun m hm => ?_
        have hmgt : r < m := by
          by_contra hle; push Not at hle
          exact (Finsupp.mem_support_iff.mp hm) (hx m hle)
        simp [v, show m + 1 ≠ k by omega]
      · intro n x hx k hk
        have hE : E q lam n x = ∑ m ∈ x.support, x m • E q lam n (v m) := by
          conv_lhs => rw [← Finsupp.sum_single x]
          rw [Finsupp.sum, map_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [show Finsupp.single m (x m) = x m • v m by simp [v], map_smul]
        rw [hE, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun m hm => ?_
        have hmgt : r < m := by
          by_contra hle; push Not at hle
          exact (Finsupp.mem_support_iff.mp hm) (hx m hle)
        simp only [E, op_apply_v]
        by_cases hnm : n ≤ m
        · rw [if_pos hnm]
          by_cases heq : m - n = k
          · have hlt_m : r.toNat < m := by omega
            have hle_k : k ≤ r.toNat := by omega
            have hmem : r.toNat - k ∈ Finset.range n := Finset.mem_range.mpr (by omega)
            have hdvd : (l : ℤ) ∣ lam - m + n - (r.toNat - k : ℕ) := by
              have hval : lam - (m : ℤ) + n - ((r.toNat - k : ℕ) : ℤ) = lam - r := by omega
              rw [hval]
              exact ⟨lam / l, by linarith [Int.mul_ediv_add_emod lam l]⟩
            have hprod0 : ∏ j ∈ Finset.range n, qn q (lam - m + n - (j : ℤ)) = 0 :=
              Finset.prod_eq_zero (f := fun j : ℕ => qn q (lam - m + n - (j : ℤ)))
                hmem ((hqn0 _).mpr hdvd)
            simp [hprod0]
          · simp [v, heq]
        · rw [if_neg hnm]; simp
      · intro x hx k m hm
        by_cases hmk : m = k
        · subst hmk; simp [hx m hm]
        · simp [hmk]
    have hN_ne : N ≠ ⊤ := by
      intro htop
      have hv0 : v 0 ∈ N := by rw [htop]; trivial
      have := hv0 0 hr0
      simp [v] at this
    refine ⟨N, fun _ => Iff.rfl, hN_sub, hN_ne, ?_⟩
    intro W hW hWne x hx
    by_contra hxN
    apply hWne
    have hex : ∃ k : ℕ, (k : ℤ) ≤ r ∧ x k ≠ 0 := by
      by_contra hall; push Not at hall; exact hxN hall
    obtain ⟨k, hkr, hxk⟩ := hex
    have hvk : v k ∈ W := by
      have hs := hW.2.2 x hx k
      have := W.smul_mem (x k)⁻¹ hs
      simpa [v, inv_mul_cancel₀ hxk] using this
    have hv0 : v 0 ∈ W := by
      have hEk := hW.2.1 k (v k) hvk
      simp only [E, op_apply_v, le_refl, ↓reduceIte, Nat.sub_self, gb_self, one_mul] at hEk
      have hprod_ne : ∏ j ∈ Finset.range k, qn q (lam - k + k - j) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
        intro hz
        have hd := (hqn0 _).mp hz
        have hjlt : j < k := Finset.mem_range.mp hj
        rw [show lam - (k : ℤ) + k - j = lam - j by ring] at hd
        have hd' : (l : ℤ) ∣ r - j := by
          have : r - j = (lam - j) - l * (lam / l) := by linarith [Int.mul_ediv_add_emod lam l]
          rw [this]
          exact dvd_sub hd (dvd_mul_right _ _)
        have hpos : (0 : ℤ) < r - j := by omega
        have hlt : r - j < l := by omega
        exact absurd (Int.le_of_dvd hpos hd') (by omega)
      have := W.smul_mem (∏ j ∈ Finset.range k, qn q (lam - k + k - j))⁻¹ hEk
      rw [smul_smul, inv_mul_cancel₀ hprod_ne, one_smul] at this
      exact this
    have hvall : ∀ m : ℕ, v m ∈ W := by
      intro m
      induction m with
      | zero => exact hv0
      | succ m ih => exact hW.1 (v m) ih |> fun h => by simpa [F, op_apply_v] using h
    rw [eq_top_iff]
    intro y _
    rw [← Finsupp.sum_single y]
    refine W.sum_mem fun m _ => ?_
    have : Finsupp.single m (y m) = y m • v m := by simp [v]
    rw [this]
    exact W.smul_mem (y m) (hvall m)

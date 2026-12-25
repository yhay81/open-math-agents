import OMAStatements.S_mo_142586
import Mathlib

open OMA.S_mo_142586

theorem OMA.solution : type_of% @OMA.S_mo_142586.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · classical
    intro ι s a b hb hpos
    refine ⟨s.sup fun i => if 0 < b i then ⌈max 0 (-a i) / b i⌉₊ + 1 else 0, ?_⟩
    intro m hm i hi
    rcases (hb i hi).eq_or_lt with h0 | hlt
    · rw [← h0, mul_zero, add_zero]
      exact hpos i hi h0.symm
    · have hle_sup : ⌈max 0 (-a i) / b i⌉₊ + 1 ≤
          s.sup (fun j => if 0 < b j then ⌈max 0 (-a j) / b j⌉₊ + 1 else 0) := by
        simpa [hlt] using Finset.le_sup (f := fun j => if 0 < b j then ⌈max 0 (-a j) / b j⌉₊ + 1 else 0) hi
      have hceil : max 0 (-a i) / b i ≤ (⌈max 0 (-a i) / b i⌉₊ : ℝ) := Nat.le_ceil _
      have hm_gt : max 0 (-a i) / b i < (m : ℝ) := by
        have hm' : ((⌈max 0 (-a i) / b i⌉₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast le_trans hle_sup hm
        push_cast at hm'
        linarith
      have hmul : max 0 (-a i) < (m : ℝ) * b i := (div_lt_iff₀ hlt).mp hm_gt
      have hneg : -a i < (m : ℝ) * b i := lt_of_le_of_lt (le_max_right _ _) hmul
      linarith
  · intro D2 DH H2 hcase
    rcases hcase with hH | ⟨hH, hDH⟩ | ⟨hH, hDH, hD2⟩
    · refine ⟨⌈(2 * |DH| + |D2| + 1) / H2⌉₊ + 1, fun m hm => ?_⟩
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
        have : 1 ≤ m := by omega
        exact_mod_cast this
      have hceil : (2 * |DH| + |D2| + 1) / H2 ≤ (⌈(2 * |DH| + |D2| + 1) / H2⌉₊ : ℝ) :=
        Nat.le_ceil _
      have hm_gt : (2 * |DH| + |D2| + 1) / H2 < (m : ℝ) := by
        have hm' : ((⌈(2 * |DH| + |D2| + 1) / H2⌉₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast hm
        push_cast at hm'
        linarith
      have hmul : 2 * |DH| + |D2| + 1 < (m : ℝ) * H2 := (div_lt_iff₀ hH).mp hm_gt
      nlinarith [neg_abs_le DH, neg_abs_le D2, abs_nonneg DH, abs_nonneg D2]
    · refine ⟨⌈|D2| / (2 * DH)⌉₊ + 1, fun m hm => ?_⟩
      have h2DH : 0 < 2 * DH := by linarith
      have hceil : |D2| / (2 * DH) ≤ (⌈|D2| / (2 * DH)⌉₊ : ℝ) := Nat.le_ceil _
      have hm_gt : |D2| / (2 * DH) < (m : ℝ) := by
        have hm' : ((⌈|D2| / (2 * DH)⌉₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast hm
        push_cast at hm'
        linarith
      have hmul : |D2| < (m : ℝ) * (2 * DH) := (div_lt_iff₀ h2DH).mp hm_gt
      have hD : -|D2| ≤ D2 := neg_abs_le D2
      rw [hH]; nlinarith
    · refine ⟨0, fun m _ => ?_⟩
      rw [hH, hDH]; linarith
  · intro α β _ S c d₁ d₂ t h1 h2 ht
    constructor
    · intro i hi
      have hadd : (∑ j : β, (d₁ j + d₂ j) * c i j) =
          (∑ j : β, d₁ j * c i j) + (∑ j : β, d₂ j * c i j) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
      rw [hadd]
      exact add_pos (h1 i hi) (h2 i hi)
    · intro i hi
      have hmul : (∑ j : β, (t * d₁ j) * c i j) = t * ∑ j : β, d₁ j * c i j := by
        simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [hmul]
      exact mul_pos ht (h1 i hi)
  · intro a b m ha hb
    have hmb : 0 ≤ (m : ℝ) * b := mul_nonneg (Nat.cast_nonneg m) hb
    linarith

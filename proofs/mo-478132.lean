import OMAStatements.S_mo_478132
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

open Filter Topology

namespace OMA_Helpers

private lemma card_partition_le (d : ℕ) :
    Fintype.card (Nat.Partition d) ≤ (d + 1) ^ d := by
  let f : Nat.Partition d → (Fin d → Fin (d + 1)) := fun P i =>
    ⟨P.parts.count (i.val + 1), by
      have hsum : (i.val + 1) * P.parts.count (i.val + 1) ≤ P.parts.sum := by
        have hle : Multiset.replicate (P.parts.count (i.val + 1)) (i.val + 1) ≤ P.parts :=
          Multiset.le_count_iff_replicate_le.mp (le_refl _)
        calc
          (i.val + 1) * P.parts.count (i.val + 1)
              = (Multiset.replicate (P.parts.count (i.val + 1)) (i.val + 1)).sum := by
                rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
          _ ≤ P.parts.sum := by
                obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
                conv_rhs => rw [ht, Multiset.sum_add]
                exact Nat.le_add_right _ _
      rw [P.parts_sum] at hsum
      have h1 : P.parts.count (i.val + 1) ≤ (i.val + 1) * P.parts.count (i.val + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos i.val)
      omega⟩
  have hfinj : Function.Injective f := by
    intro P Q hPQ
    apply Nat.Partition.ext
    ext k
    by_cases hk0 : k = 0
    · subst hk0
      have hP0 : 0 ∉ P.parts := fun h => Nat.lt_irrefl 0 (P.parts_pos h)
      have hQ0 : 0 ∉ Q.parts := fun h => Nat.lt_irrefl 0 (Q.parts_pos h)
      rw [Multiset.count_eq_zero.mpr hP0, Multiset.count_eq_zero.mpr hQ0]
    · by_cases hkd : k ≤ d
      · have hidx : k - 1 < d := by omega
        have h := congr_arg Fin.val (congr_fun hPQ ⟨k - 1, hidx⟩)
        have hk1 : k - 1 + 1 = k := by omega
        simpa [f, hk1] using h
      · have hPk : k ∉ P.parts := by
          intro hmem
          have hle : k ≤ P.parts.sum := Multiset.le_sum_of_mem hmem
          rw [P.parts_sum] at hle
          omega
        have hQk : k ∉ Q.parts := by
          intro hmem
          have hle : k ≤ Q.parts.sum := Multiset.le_sum_of_mem hmem
          rw [Q.parts_sum] at hle
          omega
        rw [Multiset.count_eq_zero.mpr hPk, Multiset.count_eq_zero.mpr hQk]
  calc
    Fintype.card (Nat.Partition d) ≤ Fintype.card (Fin d → Fin (d + 1)) :=
      Fintype.card_le_of_injective f hfinj
    _ = (d + 1) ^ d := by simp

private lemma tendsto_inv_three_mul :
    Tendsto (fun d : ℕ => (1 : ℝ) / (3 * (d : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun d : ℕ => (1 : ℝ) / (d : ℝ)) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h2 := h1.const_mul ((1 : ℝ) / 3)
  simp only [mul_zero] at h2
  refine h2.congr fun d => ?_
  ring

private lemma exp_bound {d : ℕ} (hd : 1 ≤ d) :
    3 * d ^ 3 + 3 * d ^ 2 ≥ 4 * d + 1 := by
  have h1 : d ≤ d ^ 2 := by nlinarith
  have h2 : d ^ 2 ≤ d ^ 3 := by nlinarith
  nlinarith

private lemma tendsto_partition_ratio :
    Tendsto
      (fun d : ℕ =>
        (Fintype.card (Nat.Partition d) : ℝ) /
          ((3 * (d : ℝ)) ^ (3 * d ^ 3 + 3 * d ^ 2)))
      atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ tendsto_inv_three_mul
  · refine Eventually.of_forall fun d => ?_
    positivity
  · refine eventually_atTop.mpr ⟨1, fun d hd => ?_⟩
    have hdR : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    have h3d_pos : (0 : ℝ) < 3 * (d : ℝ) := by linarith
    have h3d_ge1 : (1 : ℝ) ≤ 3 * (d : ℝ) := by linarith
    have hcard : (Fintype.card (Nat.Partition d) : ℝ) ≤ (3 * (d : ℝ)) ^ d := by
      calc
        (Fintype.card (Nat.Partition d) : ℝ) ≤ ((d + 1 : ℕ) ^ d : ℕ) := by
          exact_mod_cast card_partition_le d
        _ = ((d : ℝ) + 1) ^ d := by push_cast; rfl
        _ ≤ (3 * (d : ℝ)) ^ d := by
          gcongr
          linarith
    have hexp : d + 1 ≤ 3 * d ^ 3 + 3 * d ^ 2 := by
      have := exp_bound hd
      omega
    have hden : (3 * (d : ℝ)) ^ (d + 1) ≤ (3 * (d : ℝ)) ^ (3 * d ^ 3 + 3 * d ^ 2) :=
      pow_le_pow_right₀ h3d_ge1 hexp
    have hden_pos : (0 : ℝ) < (3 * (d : ℝ)) ^ (d + 1) := pow_pos h3d_pos _
    calc
      (Fintype.card (Nat.Partition d) : ℝ) / ((3 * (d : ℝ)) ^ (3 * d ^ 3 + 3 * d ^ 2))
          ≤ (3 * (d : ℝ)) ^ d / ((3 * (d : ℝ)) ^ (d + 1)) := by
            exact div_le_div₀ (by positivity) hcard hden_pos hden
      _ = 1 / (3 * (d : ℝ)) := by
            rw [pow_succ, div_mul_eq_div_div, div_self (pow_ne_zero d h3d_pos.ne')]

private lemma tendsto_hr_ratio :
    Tendsto
      (fun d : ℕ =>
        ((1 / (4 * (d : ℝ) * Real.sqrt 3)) *
          Real.exp (Real.pi * Real.sqrt (2 * (d : ℝ) / 3))) /
          ((3 * (d : ℝ)) ^ (3 * d ^ 3 + 3 * d ^ 2)))
      atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ tendsto_inv_three_mul
  · refine Eventually.of_forall fun d => ?_
    positivity
  · refine eventually_atTop.mpr ⟨1, fun d hd => ?_⟩
    have hdR : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    have h3d_pos : (0 : ℝ) < 3 * (d : ℝ) := by linarith
    have h3d_ge1 : (1 : ℝ) ≤ 3 * (d : ℝ) := by linarith
    have hsqrt3 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hpref : (1 : ℝ) / (4 * (d : ℝ) * Real.sqrt 3) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have hsqrt_le : Real.sqrt (2 * (d : ℝ) / 3) ≤ (d : ℝ) := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have harg : Real.pi * Real.sqrt (2 * (d : ℝ) / 3) ≤ 4 * (d : ℝ) := by
      have hpi : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
      have hpi0 : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
      have hsq0 : (0 : ℝ) ≤ Real.sqrt (2 * (d : ℝ) / 3) := Real.sqrt_nonneg _
      nlinarith
    have hexp1 : Real.exp 1 ≤ 3 := by
      linarith [Real.exp_one_lt_d9]
    have hexp_le : Real.exp (Real.pi * Real.sqrt (2 * (d : ℝ) / 3)) ≤ (3 * (d : ℝ)) ^ (4 * d) := by
      calc
        Real.exp (Real.pi * Real.sqrt (2 * (d : ℝ) / 3))
            ≤ Real.exp (4 * (d : ℝ)) := Real.exp_le_exp.mpr harg
        _ = Real.exp (((4 * d : ℕ) : ℝ) * 1) := by push_cast; ring_nf
        _ = (Real.exp 1) ^ (4 * d) := Real.exp_nat_mul 1 (4 * d)
        _ ≤ 3 ^ (4 * d) := pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 _
        _ ≤ (3 * (d : ℝ)) ^ (4 * d) := by
          gcongr
          linarith
    have hnum : (1 / (4 * (d : ℝ) * Real.sqrt 3)) *
        Real.exp (Real.pi * Real.sqrt (2 * (d : ℝ) / 3)) ≤ (3 * (d : ℝ)) ^ (4 * d) := by
      calc
        (1 / (4 * (d : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (d : ℝ) / 3))
            ≤ 1 * (3 * (d : ℝ)) ^ (4 * d) := by
              exact mul_le_mul hpref hexp_le (Real.exp_pos _).le (by norm_num)
        _ = (3 * (d : ℝ)) ^ (4 * d) := one_mul _
    have hexp : 4 * d + 1 ≤ 3 * d ^ 3 + 3 * d ^ 2 := exp_bound hd
    have hden : (3 * (d : ℝ)) ^ (4 * d + 1) ≤ (3 * (d : ℝ)) ^ (3 * d ^ 3 + 3 * d ^ 2) :=
      pow_le_pow_right₀ h3d_ge1 hexp
    have hden_pos : (0 : ℝ) < (3 * (d : ℝ)) ^ (4 * d + 1) := pow_pos h3d_pos _
    calc
      ((1 / (4 * (d : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (d : ℝ) / 3))) /
          ((3 * (d : ℝ)) ^ (3 * d ^ 3 + 3 * d ^ 2))
          ≤ (3 * (d : ℝ)) ^ (4 * d) / ((3 * (d : ℝ)) ^ (4 * d + 1)) := by
            exact div_le_div₀ (by positivity) hnum hden_pos hden
      _ = 1 / (3 * (d : ℝ)) := by
            rw [pow_succ, div_mul_eq_div_div, div_self (pow_ne_zero (4 * d) h3d_pos.ne')]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_478132.main :=
  ⟨OMA_Helpers.tendsto_partition_ratio, OMA_Helpers.tendsto_hr_ratio⟩

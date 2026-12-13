import OMAStatements.S_mo_220687
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open OMA.S_mo_220687

theorem OMA.solution : type_of% @OMA.S_mo_220687.main := by
  constructor
  · intro X hX f
    rcases X.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 0, Set.empty_subset _⟩
    · obtain ⟨g, rfl⟩ := hX.exists_eq_range hne
      have hex : ∀ n : ℕ, ∃ q : ℚ,
          g n ∈ Set.Ioo (q : ℝ) ((q : ℝ) + (2 : ℝ) ^ (-(f n : ℤ))) := by
        intro n
        have hδ : (0 : ℝ) < (2 : ℝ) ^ (-(f n : ℤ)) := by positivity
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (g n) hδ)
        exact ⟨q, hq2, by linarith⟩
      choose a ha using hex
      refine ⟨a, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact Set.mem_iUnion.mpr ⟨n, ha n⟩
  · intro X hX
    have hle : ∀ k : ℕ, MeasureTheory.volume X ≤ (2⁻¹ : ENNReal) ^ k := by
      intro k
      obtain ⟨a, ha⟩ := hX (fun n => k + n + 1)
      calc
        MeasureTheory.volume X
            ≤ MeasureTheory.volume
                (⋃ n : ℕ, Set.Ioo (a n : ℝ) ((a n : ℝ) + (2 : ℝ) ^ (-((k + n + 1 : ℕ) : ℤ)))) :=
          MeasureTheory.measure_mono ha
        _ ≤ ∑' n : ℕ, MeasureTheory.volume
                (Set.Ioo (a n : ℝ) ((a n : ℝ) + (2 : ℝ) ^ (-((k + n + 1 : ℕ) : ℤ)))) :=
          MeasureTheory.measure_iUnion_le _
        _ = ∑' n : ℕ, (2⁻¹ : ENNReal) ^ (k + n + 1) := by
          congr 1
          ext n
          rw [Real.volume_Ioo, add_sub_cancel_left, zpow_neg, zpow_natCast, ← inv_pow]
          rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
          norm_num
        _ = (2⁻¹ : ENNReal) ^ k * ∑' n : ℕ, (2⁻¹ : ENNReal) ^ (n + 1) := by
          rw [← ENNReal.tsum_mul_left]
          congr 1
          ext n
          rw [add_assoc, pow_add]
        _ = (2⁻¹ : ENNReal) ^ k := by
          have hsum : (∑' n : ℕ, (2⁻¹ : ENNReal) ^ (n + 1)) = 1 := by
            have h1 : (∑' n : ℕ, (2⁻¹ : ENNReal) ^ (n + 1)) =
                (2⁻¹ : ENNReal) * ∑' n : ℕ, (2⁻¹ : ENNReal) ^ n := by
              rw [← ENNReal.tsum_mul_left]
              congr 1
              ext n
              rw [pow_succ']
            rw [h1, ENNReal.tsum_geometric]
            have hsub : (1 : ENNReal) - 2⁻¹ = 2⁻¹ := by
              conv_lhs => rw [← ENNReal.inv_two_add_inv_two]
              exact ENNReal.add_sub_cancel_right (by simp)
            rw [hsub, ENNReal.mul_inv_cancel (by simp) (by simp)]
          rw [hsum, mul_one]
    have htend : Filter.Tendsto (fun k : ℕ => (2⁻¹ : ENNReal) ^ k) Filter.atTop (nhds 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    have h0 : MeasureTheory.volume X ≤ 0 :=
      ge_of_tendsto htend (Filter.Eventually.of_forall hle)
    exact nonpos_iff_eq_zero.mp h0

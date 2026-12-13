import OMAStatements.S_mo_422715
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open OMA.S_mo_422715

private lemma holderSeminorm_nonneg {B : Type} [NormedAddCommGroup B]
    {U : Set ℂ} {α : ℝ} {F : ℂ → B} (hF : BddAbove (holderSet U α F)) :
    0 ≤ holderSeminorm U α F := by
  unfold holderSeminorm
  by_cases hne : (holderSet U α F).Nonempty
  · obtain ⟨r, hr⟩ := hne
    obtain ⟨z, _, w, _, hpos, _, rfl⟩ := hr
    have hr0 : 0 ≤ ‖F z - F w‖ / ‖z - w‖ ^ α :=
      div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    exact hr0.trans (le_csSup hF ⟨z, by assumption, w, by assumption, hpos, by assumption, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]

theorem OMA.solution : type_of% @OMA.S_mo_422715.main := by
  intro B _ _ U α hconv hα
  refine ⟨?_, ?_, ?_⟩
  · intro F G hF hG
    unfold holderSeminorm
    by_cases hne : (holderSet U α (F + G)).Nonempty
    · refine csSup_le hne ?_
      rintro _ ⟨z, hz, w, hw, hpos, hlt, rfl⟩
      have hden : 0 < ‖z - w‖ ^ α := Real.rpow_pos_of_pos hpos α
      have htri : ‖(F + G) z - (F + G) w‖ ≤ ‖F z - F w‖ + ‖G z - G w‖ := by
        have heq : (F + G) z - (F + G) w = (F z - F w) + (G z - G w) := by
          simp only [Pi.add_apply]; abel
        rw [heq]
        exact norm_add_le _ _
      have h1 : ‖F z - F w‖ / ‖z - w‖ ^ α ≤ sSup (holderSet U α F) :=
        le_csSup hF ⟨z, hz, w, hw, hpos, hlt, rfl⟩
      have h2 : ‖G z - G w‖ / ‖z - w‖ ^ α ≤ sSup (holderSet U α G) :=
        le_csSup hG ⟨z, hz, w, hw, hpos, hlt, rfl⟩
      calc
        ‖(F + G) z - (F + G) w‖ / ‖z - w‖ ^ α
          ≤ (‖F z - F w‖ + ‖G z - G w‖) / ‖z - w‖ ^ α :=
            div_le_div_of_nonneg_right htri hden.le
        _ = ‖F z - F w‖ / ‖z - w‖ ^ α + ‖G z - G w‖ / ‖z - w‖ ^ α := add_div _ _ _
        _ ≤ sSup (holderSet U α F) + sSup (holderSet U α G) := add_le_add h1 h2
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
      exact add_nonneg (holderSeminorm_nonneg hF) (holderSeminorm_nonneg hG)
  · intro c F hF
    unfold holderSeminorm
    by_cases hne : (holderSet U α F).Nonempty
    · have hcF_bdd : BddAbove (holderSet U α (c • F)) := by
        obtain ⟨M, hM⟩ := hF
        refine ⟨‖c‖ * M, ?_⟩
        rintro _ ⟨z, hz, w, hw, hpos, hlt, rfl⟩
        have hsm : ‖(c • F) z - (c • F) w‖ = ‖c‖ * ‖F z - F w‖ := by
          simp only [Pi.smul_apply, ← smul_sub, norm_smul]
        rw [hsm, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hM ⟨z, hz, w, hw, hpos, hlt, rfl⟩) (norm_nonneg c)
      have hne' : (holderSet U α (c • F)).Nonempty := by
        obtain ⟨_, z, hz, w, hw, hpos, hlt, rfl⟩ := hne
        exact ⟨_, z, hz, w, hw, hpos, hlt, rfl⟩
      apply le_antisymm
      · refine csSup_le hne' ?_
        rintro _ ⟨z, hz, w, hw, hpos, hlt, rfl⟩
        have hsm : ‖(c • F) z - (c • F) w‖ = ‖c‖ * ‖F z - F w‖ := by
          simp only [Pi.smul_apply, ← smul_sub, norm_smul]
        rw [hsm, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left
          (le_csSup hF ⟨z, hz, w, hw, hpos, hlt, rfl⟩) (norm_nonneg c)
      · by_cases hc0 : c = 0
        · subst hc0
          simp only [norm_zero, zero_mul]
          exact holderSeminorm_nonneg hcF_bdd
        · have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
          rw [← le_div_iff₀' hcpos]
          refine csSup_le hne ?_
          rintro _ ⟨z, hz, w, hw, hpos, hlt, rfl⟩
          rw [le_div_iff₀' hcpos]
          have hmem : ‖c‖ * (‖F z - F w‖ / ‖z - w‖ ^ α) ∈ holderSet U α (c • F) := by
            refine ⟨z, hz, w, hw, hpos, hlt, ?_⟩
            have hsm : ‖(c • F) z - (c • F) w‖ = ‖c‖ * ‖F z - F w‖ := by
              simp only [Pi.smul_apply, ← smul_sub, norm_smul]
            rw [hsm, mul_div_assoc]
          exact le_csSup hcF_bdd hmem
    · have hemptyF : holderSet U α F = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
      have hemptycF : holderSet U α (c • F) = ∅ := by
        ext r
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨z, hz, w, hw, hpos, hlt, -⟩
        have : ‖F z - F w‖ / ‖z - w‖ ^ α ∈ holderSet U α F := ⟨z, hz, w, hw, hpos, hlt, rfl⟩
        rw [hemptyF] at this
        exact this
      rw [hemptyF, hemptycF, Real.sSup_empty, mul_zero]
  · intro F hF hzero z hz w hw
    by_cases hzw : z = w
    · rw [hzw]
    · have hdist_pos : 0 < ‖w - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hzw))
      obtain ⟨N, hN⟩ := exists_nat_gt ‖w - z‖
      have hNpos : (0 : ℝ) < N := hdist_pos.trans hN
      let p : ℕ → ℂ := fun k => ((1 - (k : ℝ) / N) : ℝ) • z + (((k : ℝ) / N) : ℝ) • w
      have hp_mem : ∀ k ≤ N, p k ∈ U := by
        intro k hk
        have hkN : (k : ℝ) ≤ N := Nat.cast_le.2 hk
        have ht0 : 0 ≤ (k : ℝ) / N := div_nonneg (Nat.cast_nonneg k) hNpos.le
        have ht1 : 0 ≤ 1 - (k : ℝ) / N := by
          rw [sub_nonneg, div_le_one hNpos]; exact hkN
        have hsum : (1 - (k : ℝ) / N) + (k : ℝ) / N = 1 := by ring
        exact hconv hz hw ht1 ht0 hsum
      have hp_step : ∀ k < N, F (p (k + 1)) = F (p k) := by
        intro k hk
        have hdiff : p (k + 1) - p k = ((1 / (N : ℝ)) : ℝ) • (w - z) := by
          simp only [p, Complex.real_smul]
          push_cast
          ring
        have hnorm : ‖p (k + 1) - p k‖ = ‖w - z‖ / N := by
          rw [hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hNpos.le),
              one_div, inv_mul_eq_div]
        have hpos : 0 < ‖p (k + 1) - p k‖ := by rw [hnorm]; exact div_pos hdist_pos hNpos
        have hlt : ‖p (k + 1) - p k‖ < 1 := by rw [hnorm, div_lt_one hNpos]; exact hN
        have hmem : ‖F (p (k + 1)) - F (p k)‖ / ‖p (k + 1) - p k‖ ^ α ∈ holderSet U α F :=
          ⟨p (k + 1), hp_mem (k + 1) hk, p k, hp_mem k hk.le, hpos, hlt, rfl⟩
        have hle : ‖F (p (k + 1)) - F (p k)‖ / ‖p (k + 1) - p k‖ ^ α ≤ 0 := by
          rw [← hzero]
          exact le_csSup hF hmem
        have hden : 0 < ‖p (k + 1) - p k‖ ^ α := Real.rpow_pos_of_pos hpos α
        have hnorm0 : ‖F (p (k + 1)) - F (p k)‖ ≤ 0 := by
          simpa using (div_le_iff₀ hden).1 hle
        exact sub_eq_zero.1 (norm_le_zero_iff.1 hnorm0)
      have hind : ∀ k ≤ N, F (p k) = F z := by
        intro k hk
        induction k with
        | zero => simp [p]
        | succ k ih =>
          rw [hp_step k hk, ih (Nat.le_of_succ_le hk)]
      have hN_eq : p N = w := by
        simp only [p, div_self hNpos.ne', sub_self, zero_smul, zero_add, one_smul]
      rw [← hN_eq]
      exact (hind N le_rfl).symm

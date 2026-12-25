import OMAStatements.S_mo_428606
import Mathlib

open OMA.S_mo_428606

private lemma oneEnded_of_homeomorph {X : Type _} {Y : Type _}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (hX : OneEnded X) :
    OneEnded Y := by
  intro K hK
  obtain ⟨L, hL, hKL, hjoin⟩ := hX (e ⁻¹' K) (e.isCompact_preimage.mpr hK)
  refine ⟨e '' L, hL.image e.continuous, ?_, fun x y hx hy => ?_⟩
  · intro y hy
    exact ⟨e.symm y, hKL (by simpa using hy), e.apply_symm_apply y⟩
  · have hx' : e.symm x ∉ L := fun hm => hx ⟨e.symm x, hm, e.apply_symm_apply x⟩
    have hy' : e.symm y ∉ L := fun hm => hy ⟨e.symm y, hm, e.apply_symm_apply y⟩
    obtain ⟨γ, hγ⟩ := hjoin (e.symm x) (e.symm y) hx' hy'
    refine ⟨(γ.map e.continuous).cast (e.apply_symm_apply x).symm (e.apply_symm_apply y).symm,
      fun t ht => hγ t ?_⟩
    simpa using ht

theorem OMA.solution : type_of% @OMA.S_mo_428606.main := by
  have hinv : ∀ (X : Type _) (Y : Type _) [TopologicalSpace X] [TopologicalSpace Y],
      (X ≃ₜ Y) → (OneEnded X ↔ OneEnded Y) :=
    fun _ _ _ _ e => ⟨oneEnded_of_homeomorph e, oneEnded_of_homeomorph e.symm⟩
  have heuc : ∀ n : ℕ, 2 ≤ n → OneEnded (EuclideanSpace ℝ (Fin n)) := by
    intro n hn K hK
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    let R : ℝ := max R₀ 0 + 1
    have hRpos : 0 < R := by dsimp [R]; linarith [le_max_right R₀ 0]
    have hKL : K ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
      intro x hx
      have h1 : dist x 0 ≤ R₀ := hR₀ hx
      rw [Metric.mem_closedBall]
      dsimp [R]
      linarith [le_max_left R₀ 0]
    refine ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, hKL, fun x y hx hy => ?_⟩
    have hxR : R < ‖x‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx; exact hx
    have hyR : R < ‖y‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy; exact hy
    have not_in_K : ∀ z : EuclideanSpace ℝ (Fin n), R < ‖z‖ → z ∉ K := fun z hz hm => by
      have := hKL hm
      rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith
    have seg_join : ∀ (a b : EuclideanSpace ℝ (Fin n)), R < ‖a‖ → R < ‖b‖ →
        (∀ s : ℝ, 0 ≤ s → s ≤ 1 → (1 - s) • a + s • b ≠ 0) →
        ∃ γ : Path a b, ∀ t : unitInterval, R < ‖γ t‖ := by
      intro a b ha hb hnz
      let f : unitInterval → EuclideanSpace ℝ (Fin n) := fun t =>
        let v := (1 - (t : ℝ)) • a + (t : ℝ) • b
        let rad := (1 - (t : ℝ)) * ‖a‖ + (t : ℝ) * ‖b‖
        (rad / ‖v‖) • v
      have hrad_gt : ∀ t : unitInterval, R < (1 - (t : ℝ)) * ‖a‖ + (t : ℝ) * ‖b‖ := fun t => by
        have h0 : 0 ≤ (t : ℝ) := t.2.1
        have h1 : (t : ℝ) ≤ 1 := t.2.2
        by_cases ht0 : (t : ℝ) = 0
        · simp [ht0, ha]
        · nlinarith [mul_pos (lt_of_le_of_ne h0 (Ne.symm ht0)) (sub_pos.mpr hb),
            mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr ha.le)]
      have hcont_v : Continuous (fun t : unitInterval => (1 - (t : ℝ)) • a + (t : ℝ) • b) :=
        ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)
      have hcont_r : Continuous (fun t : unitInterval => (1 - (t : ℝ)) * ‖a‖ + (t : ℝ) * ‖b‖) :=
        ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)
      have hcont_f : Continuous f :=
        (hcont_r.div hcont_v.norm (fun t => norm_ne_zero_iff.mpr (hnz t t.2.1 t.2.2))).smul hcont_v
      refine ⟨{
        toFun := f
        continuous_toFun := hcont_f
        source' := by
          dsimp only [f]
          simp [div_self (ne_of_gt (lt_trans hRpos ha))]
        target' := by
          dsimp only [f]
          simp [div_self (ne_of_gt (lt_trans hRpos hb))]
      }, fun t => ?_⟩
      change R < ‖f t‖
      dsimp only [f]
      have hv_pos : 0 < ‖(1 - (t : ℝ)) • a + (t : ℝ) • b‖ :=
        norm_pos_iff.mpr (hnz t t.2.1 t.2.2)
      have hrad_pos : 0 < (1 - (t : ℝ)) * ‖a‖ + (t : ℝ) * ‖b‖ := lt_trans hRpos (hrad_gt t)
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hrad_pos.le hv_pos.le),
        div_mul_cancel₀ _ hv_pos.ne']
      exact hrad_gt t
    have hnot_opp : ∀ (a b : EuclideanSpace ℝ (Fin n)), a ≠ 0 → b ≠ 0 →
        ¬ (∃ c : ℝ, 0 < c ∧ b = -c • a) →
        ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (1 - s) • a + s • b ≠ 0 := by
      intro a b ha hb hno s hs0 hs1 hzero
      by_cases hs : s = 0
      · subst hs; simp at hzero; exact ha hzero
      by_cases hs' : s = 1
      · subst hs'; simp at hzero; exact hb hzero
      have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
      have h1spos : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs1 hs')
      apply hno
      refine ⟨(1 - s) / s, div_pos h1spos hspos, ?_⟩
      have heq : s • b = -(1 - s) • a := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hzero
      calc b = s⁻¹ • (s • b) := by rw [← mul_smul, inv_mul_cancel₀ hspos.ne', one_smul]
        _ = s⁻¹ • (-(1 - s) • a) := by rw [heq]
        _ = -((1 - s) / s) • a := by
          rw [← mul_smul]; congr 1; ring
    have ha0 : x ≠ 0 := norm_ne_zero_iff.mp (lt_trans hRpos hxR).ne'
    have hb0 : y ≠ 0 := norm_ne_zero_iff.mp (lt_trans hRpos hyR).ne'
    by_cases h1 : ∃ c : ℝ, 0 < c ∧ y = -c • x
    · -- pick a nonzero vector orthogonal to x using n ≥ 2
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      have hi : i0 ≠ i1 := fun h => by
        have := congrArg Fin.val h
        simp [i0, i1] at this
      let w : EuclideanSpace ℝ (Fin n) :=
        x i1 • EuclideanSpace.single i0 (1 : ℝ) - x i0 • EuclideanSpace.single i1 (1 : ℝ)
      let e₀ : EuclideanSpace ℝ (Fin n) :=
        if w = 0 then EuclideanSpace.single i1 (1 : ℝ) else w
      have he0_ne : e₀ ≠ 0 := by
        dsimp only [e₀]
        split_ifs with hw
        · intro h0
          have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i1) h0
          simp at this
        · exact hw
      have hxw : ∀ c : ℝ, e₀ ≠ c • x := by
        dsimp only [e₀]
        split_ifs with hw
        · intro c hc
          have hx1 : x i1 = 0 := by
            have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i0) hw
            simp [w, hi] at this
            exact this
          have h1' := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i1) hc
          simp [hx1] at h1'
        · intro c hc
          have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i0) hc
          have h1' := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i1) hc
          simp [w, hi, hi.symm] at h0' h1'
          have hsq1 : (x i1) ^ 2 = c * x i0 * x i1 := by
            calc (x i1) ^ 2 = x i1 * x i1 := sq _
              _ = (c * x i0) * x i1 := by rw [← h0']
          have hsq2 : -(x i0) ^ 2 = c * x i0 * x i1 := by
            calc -(x i0) ^ 2 = x i0 * (-x i0) := by ring
              _ = x i0 * (c * x i1) := by rw [h1']
              _ = c * x i0 * x i1 := by ring
          have hx0 : x i0 = 0 := by nlinarith
          have hx1 : x i1 = 0 := by nlinarith
          apply hw
          simp [w, hx0, hx1]
      let m : EuclideanSpace ℝ (Fin n) := ((R + 1) / ‖e₀‖) • e₀
      have hm_norm : ‖m‖ = R + 1 := by
        dsimp only [m]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (norm_nonneg e₀)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr he0_ne)]
      have hmR : R < ‖m‖ := by linarith
      have hm_ne_smul : ∀ c : ℝ, m ≠ c • x := by
        intro c hc
        have hpos : (R + 1) / ‖e₀‖ ≠ 0 := div_ne_zero (by linarith) (norm_ne_zero_iff.mpr he0_ne)
        apply hxw (c * ((R + 1) / ‖e₀‖)⁻¹)
        calc e₀ = ((R + 1) / ‖e₀‖)⁻¹ • m := by
              dsimp only [m]; rw [← mul_smul, inv_mul_cancel₀ hpos, one_smul]
          _ = (c * ((R + 1) / ‖e₀‖)⁻¹) • x := by rw [hc, ← mul_smul]; congr 1; ring
      have hno1 : ¬ (∃ c : ℝ, 0 < c ∧ m = -c • x) := fun ⟨c, _, hc⟩ => hm_ne_smul (-c) hc
      have hno2 : ¬ (∃ c : ℝ, 0 < c ∧ y = -c • m) := by
        rintro ⟨c, hcpos, hc⟩
        obtain ⟨d, _, hd⟩ := h1
        apply hm_ne_smul (d / c)
        have heq : -c • m = -d • x := hc.symm.trans hd
        calc m = (-c)⁻¹ • (-c • m) := by rw [← mul_smul, inv_mul_cancel₀ (by linarith), one_smul]
          _ = (d / c) • x := by rw [heq, ← mul_smul]; congr 1; field_simp
      obtain ⟨γ1, hγ1⟩ := seg_join x m hxR hmR (hnot_opp x m ha0 (norm_ne_zero_iff.mp (lt_trans hRpos hmR).ne') hno1)
      obtain ⟨γ2, hγ2⟩ := seg_join m y hmR hyR (hnot_opp m y (norm_ne_zero_iff.mp (lt_trans hRpos hmR).ne') hb0 hno2)
      refine ⟨γ1.trans γ2, fun t => ?_⟩
      by_cases ht : (t : ℝ) ≤ 2⁻¹
      · have hval : (γ1.trans γ2) t = γ1 ⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩ := by
          simp [Path.trans_apply, ht]
        rw [hval]
        exact not_in_K _ (hγ1 _)
      · have hval : (γ1.trans γ2) t = γ2 ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩ := by
          simp [Path.trans_apply, ht]
        rw [hval]
        exact not_in_K _ (hγ2 _)
    · obtain ⟨γ, hγ⟩ := seg_join x y hxR hyR (hnot_opp x y ha0 hb0 h1)
      exact ⟨γ, fun t => not_in_K _ (hγ t)⟩
  have hnotR : ¬ OneEnded ℝ := by
    intro hR
    obtain ⟨L, hL, _, hjoin⟩ := hR {0} isCompact_singleton
    obtain ⟨B, hB⟩ := hL.isBounded.subset_closedBall (0 : ℝ)
    let M : ℝ := max B 0 + 1
    have hMpos : 0 < M := by dsimp [M]; linarith [le_max_right B 0]
    have hMp : M ∉ L := fun hm => by
      have := hB hm
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hMpos] at this
      dsimp [M] at this
      linarith [le_max_left B 0]
    have hMm : -M ∉ L := fun hm => by
      have := hB hm
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hMpos] at this
      dsimp [M] at this
      linarith [le_max_left B 0]
    obtain ⟨γ, hγ⟩ := hjoin (-M) M hMm hMp
    have h0mem : (0 : ℝ) ∈ Set.Icc (γ 0) (γ 1) := by
      rw [γ.source, γ.target]; exact ⟨by linarith, by linarith⟩
    obtain ⟨t, ht⟩ := intermediate_value_Icc (show (0 : unitInterval) ≤ 1 by norm_num)
      γ.continuous.continuousOn h0mem
    exact hγ t ht.2
  refine ⟨hinv, heuc, hnotR, fun n hn ⟨e⟩ => hnotR (oneEnded_of_homeomorph e.symm (heuc n hn))⟩

import OMAStatements.S_mo_285222
import Mathlib

open Metric

private lemma rescale_iteratedFDeriv_bound
    {X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (D : X × Y → Z) (hD : ContDiff ℝ (⊤ : ℕ∞) D) (hD0 : ∀ x : X, D (x, 0) = 0)
    (R' : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ closedBall (0 : X × Y) R',
      ‖iteratedFDeriv ℝ n (fun q : X × Y => D (q.1, e • q.2)) p‖ ≤ C * e := by
  let E := X × Y
  let F : E × ℝ → Z := fun pe => D (pe.1.1, pe.2 • pe.1.2)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    hD.comp ((contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.smul (contDiff_snd.comp contDiff_fst)))
  let ι : E →L[ℝ] E × ℝ := ContinuousLinearMap.inl ℝ E ℝ
  let Φ : E × ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) Z :=
    fun pe => (iteratedFDeriv ℝ n F pe).compContinuousLinearMap (fun _ => ι)
  have hiter_eq : ∀ (e : ℝ) (p : E),
      iteratedFDeriv ℝ n (fun q : E => D (q.1, e • q.2)) p = Φ (p, e) := by
    intro e p
    let fshift : E × ℝ → Z := fun q => F (q + ((0 : E), e))
    have hshift : (fun q : E => D (q.1, e • q.2)) = fshift ∘ ι := by
      funext q
      change D (q.1, e • q.2) = D ((q + (0 : E)).1, (0 + e) • (q + (0 : E)).2)
      simp
    rw [hshift]
    have hFshift : ContDiff ℝ (n : WithTop ℕ∞) fshift :=
      (hF.comp (contDiff_id.add contDiff_const)).of_le (WithTop.coe_le_coe.mpr le_top)
    have h2 : iteratedFDeriv ℝ n (fshift ∘ ι) p =
        (iteratedFDeriv ℝ n fshift (ι p)).compContinuousLinearMap (fun _ => ι) :=
      ι.iteratedFDeriv_comp_right (f := fshift) hFshift p (i := n) le_rfl
    have h1 : iteratedFDeriv ℝ n fshift (ι p) = iteratedFDeriv ℝ n F (p, e) := by
      have htmp := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := F) n ((0 : E), e) (ι p)
      change iteratedFDeriv ℝ n (fun z : E × ℝ => F (z + ((0 : E), e))) (ι p) =
        iteratedFDeriv ℝ n F (p, e)
      rw [htmp]
      congr 1
      ext <;> simp [ι]
    rw [h2, h1]
  have hΦ : ContDiff ℝ 1 Φ := by
    have hi : ContDiff ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ n F) :=
      hF.iteratedFDeriv_right (m := (⊤ : ℕ∞)) (i := n) (by rw [← WithTop.coe_natCast, ← WithTop.coe_add, WithTop.coe_le_coe]; simp)
    let L : ContinuousMultilinearMap ℝ (fun _ : Fin n => E × ℝ) Z →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin n => E) Z :=
      ContinuousMultilinearMap.compContinuousLinearMapL (F := Z) (fun _ : Fin n => ι)
    exact (L.contDiff.comp hi).of_le (WithTop.coe_le_coe.mpr le_top)
  let K : Set (E × ℝ) := closedBall (0 : E) R' ×ˢ Set.Icc (0 : ℝ) 1
  have hK_compact : IsCompact K := (isCompact_closedBall 0 R').prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK_compact.exists_bound_of_continuousOn
    ((hΦ.continuous_fderiv one_ne_zero).continuousOn)
  refine ⟨max C 0, le_max_right C 0, fun e he p hp => ?_⟩
  rw [hiter_eq e p]
  have hΦ0 : Φ (p, 0) = 0 := by
    rw [← hiter_eq 0 p]
    have hzero : (fun q : E => D (q.1, (0 : ℝ) • q.2)) = (0 : E → Z) := by
      funext q
      change D (q.1, (0 : ℝ) • q.2) = 0
      simp [hD0]
    rw [hzero]
    exact congrFun (iteratedFDeriv_zero (𝕜 := ℝ) (E := E) (F := Z) (n := n)) p
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := Φ)
    (s := {p} ×ˢ Set.Icc (0 : ℝ) 1) (x := (p, 0)) (y := (p, e))
    (fun pe _ => (hΦ.differentiable one_ne_zero) pe)
    (fun pe hpe => by
      have hpeK : pe ∈ K := ⟨by rw [Set.mem_singleton_iff.mp hpe.1]; exact hp, hpe.2⟩
      exact (hC pe hpeK).trans (le_max_left C 0))
    ((convex_singleton p).prod (convex_Icc 0 1))
    ⟨rfl, ⟨le_rfl, zero_le_one⟩⟩
    ⟨rfl, he⟩
  rw [hΦ0, sub_zero] at hmvt
  have hdist : ‖((p, e) : E × ℝ) - (p, 0)‖ = e := by
    have heq : ((p, e) : E × ℝ) - (p, 0) = (0, e) := by ext <;> simp
    rw [heq]
    simp [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg he.1, he.1]
  rw [hdist] at hmvt
  exact hmvt

theorem OMA.solution : type_of% @OMA.S_mo_285222.main := by
  intro X Y _ _ _ _ _ _ G H hG hH hGH hpos R hR
  have hD : ContDiff ℝ (⊤ : ℕ∞) (fun q : X × Y => G q - H q) := hG.sub hH
  have hD0 : ∀ x : X, G (x, 0) - H (x, 0) = 0 := fun x => sub_eq_zero.mpr (hGH x)
  refine ⟨fun n => ?_, ?_⟩
  · obtain ⟨C, _, hC⟩ := rescale_iteratedFDeriv_bound (fun q => G q - H q) hD hD0 R n
    exact ⟨C, hC⟩
  -- Part 2
  by_cases hnt : Nontrivial (X × Y)
  · obtain ⟨w0, hw0⟩ := exists_ne (0 : X × Y)
    have hnw0 : ‖w0‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
    have hunit : (‖w0‖⁻¹ • w0) ∈ sphere (0 : X × Y) 1 := by
      simp [norm_smul, hnw0]
    let K2 : Set (X × (X × Y)) := closedBall (0 : X) R ×ˢ sphere (0 : X × Y) 1
    have hK2_compact : IsCompact K2 := (isCompact_closedBall 0 R).prod (isCompact_sphere 0 1)
    have hK2_ne : K2.Nonempty := ⟨(0, ‖w0‖⁻¹ • w0), mem_closedBall_self hR.le, hunit⟩
    have hcont_eval : Continuous (fun xw : X × (X × Y) => H (xw.1, 0) xw.2 xw.2) := by
      have hH0 : Continuous (fun xw : X × (X × Y) => H (xw.1, 0)) :=
        hH.continuous.comp (continuous_fst.prodMk continuous_const)
      exact (hH0.clm_apply continuous_snd).clm_apply continuous_snd
    obtain ⟨pmin, hpmin, hmin⟩ := hK2_compact.exists_isMinOn hK2_ne hcont_eval.continuousOn
    have hpos_min : 0 < H (pmin.1, 0) pmin.2 pmin.2 := by
      apply hpos pmin.1 pmin.2
      intro hz
      have := mem_sphere_zero_iff_norm.mp hpmin.2
      rw [hz, norm_zero] at this
      norm_num at this
    set δ : ℝ := H (pmin.1, 0) pmin.2 pmin.2 / 2 with hδ_def
    have hδ_pos : 0 < δ := by linarith
    have hH0_lb : ∀ x ∈ closedBall (0 : X) R, ∀ w : X × Y,
        2 * δ * ‖w‖ ^ 2 ≤ H (x, 0) w w := by
      intro x hx w
      by_cases hw : w = 0
      · simp [hw]
      · have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
        let u : X × Y := ‖w‖⁻¹ • w
        have hu : u ∈ sphere (0 : X × Y) 1 := by
          simp [u, norm_smul, hnw.ne']
        have hle : 2 * δ ≤ H (x, 0) u u := by
          have hle' : H (pmin.1, 0) pmin.2 pmin.2 ≤ H (x, 0) u u :=
            hmin (show (x, u) ∈ K2 from ⟨hx, hu⟩)
          linarith [hδ_def]
        have hscale : H (x, 0) u u = ‖w‖⁻¹ ^ 2 * H (x, 0) w w := by
          simp [u, map_smul, smul_eq_mul]
          ring
        rw [hscale] at hle
        have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖w‖)
        have hcancel : ‖w‖⁻¹ ^ 2 * H (x, 0) w w * ‖w‖ ^ 2 = H (x, 0) w w := by
          field_simp [hnw.ne']
        linarith
    let K3 : Set ((X × Y) × ℝ) := closedBall (0 : X × Y) (R + 1) ×ˢ Set.Icc (0 : ℝ) 1
    let gH : (X × Y) × ℝ → (X × Y) →L[ℝ] (X × Y) →L[ℝ] ℝ := fun pe => H (pe.1.1, pe.2 • pe.1.2)
    have hgH : ContDiff ℝ 1 gH := by
      have harg : ContDiff ℝ (⊤ : ℕ∞) (fun pe : (X × Y) × ℝ => (pe.1.1, pe.2 • pe.1.2)) :=
        (contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.smul (contDiff_snd.comp contDiff_fst))
      exact (hH.comp harg).of_le (WithTop.coe_le_coe.mpr le_top)
    have hK3_compact : IsCompact K3 := (isCompact_closedBall 0 (R + 1)).prod isCompact_Icc
    obtain ⟨MH, hMH⟩ := hK3_compact.exists_bound_of_continuousOn
      ((hgH.continuous_fderiv one_ne_zero).continuousOn)
    set M : ℝ := max MH 1 with hM_def
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right MH 1)
    set e0 : ℝ := min 1 (δ / M) with he0_def
    have he0_pos : 0 < e0 := lt_min zero_lt_one (div_pos hδ_pos hM_pos)
    obtain ⟨C0, hC0_nn, hC0⟩ :=
      rescale_iteratedFDeriv_bound (fun q => G q - H q) hD hD0 (R + 1) 0
    refine ⟨C0 / δ, e0, he0_pos, fun e he x hx th hth a b => ?_⟩
    have he_Icc : e ∈ Set.Icc (0 : ℝ) 1 := ⟨he.1.le, he.2.trans (min_le_left _ _)⟩
    have hxt_mem : ((x, th) : X × Y) ∈ closedBall (0 : X × Y) (R + 1) := by
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      refine max_le ?_ ?_
      · linarith [mem_closedBall_zero_iff.mp hx]
      · linarith [mem_sphere_zero_iff_norm.mp hth]
    have hH_diff_norm : ‖H (x, e • th) - H (x, 0)‖ ≤ δ := by
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := gH)
        (s := {(x, th)} ×ˢ Set.Icc (0 : ℝ) 1) (x := ((x, th), 0)) (y := ((x, th), e))
        (fun pe _ => (hgH.differentiable one_ne_zero) pe)
        (fun pe hpe => by
          have hpeK : pe ∈ K3 := ⟨by rw [Set.mem_singleton_iff.mp hpe.1]; exact hxt_mem, hpe.2⟩
          exact (hMH pe hpeK).trans (le_max_left MH 1))
        ((convex_singleton (x, th)).prod (convex_Icc 0 1))
        ⟨rfl, ⟨le_rfl, zero_le_one⟩⟩
        ⟨rfl, he_Icc⟩
      have hdist : ‖(((x, th), e) : (X × Y) × ℝ) - ((x, th), 0)‖ = e := by
        have heq : (((x, th), e) : (X × Y) × ℝ) - ((x, th), 0) = (0, e) := by ext <;> simp
        rw [heq]
        simp [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg he.1.le, he.1.le]
      rw [hdist] at hmvt
      have hsub_eq : gH ((x, th), e) - gH ((x, th), 0) = H (x, e • th) - H (x, 0) := by
        simp [gH]
      rw [hsub_eq] at hmvt
      calc ‖H (x, e • th) - H (x, 0)‖
          ≤ M * e := hmvt
        _ ≤ M * (δ / M) := mul_le_mul_of_nonneg_left (he.2.trans (min_le_right _ _)) hM_pos.le
        _ = δ := by field_simp [hM_pos.ne']
    let w : X × Y := (a, e • b)
    have hbilin_le : ∀ (L : (X × Y) →L[ℝ] (X × Y) →L[ℝ] ℝ), |L w w| ≤ ‖L‖ * ‖w‖ ^ 2 := by
      intro L
      calc |L w w|
          = ‖L w w‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖L w‖ * ‖w‖ := ContinuousLinearMap.le_opNorm (L w) w
        _ ≤ (‖L‖ * ‖w‖) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm L w) (norm_nonneg w)
        _ = ‖L‖ * ‖w‖ ^ 2 := by ring
    have hH_lb : δ * ‖w‖ ^ 2 ≤ H (x, e • th) w w := by
      have hdiff_eval : |H (x, e • th) w w - H (x, 0) w w| ≤ δ * ‖w‖ ^ 2 := by
        have := hbilin_le (H (x, e • th) - H (x, 0))
        simpa [sub_apply] using this.trans (mul_le_mul_of_nonneg_right hH_diff_norm (sq_nonneg ‖w‖))
      have h0 := hH0_lb x hx w
      linarith [(abs_le.mp hdiff_eval).1]
    have hGH_norm : ‖G (x, e • th) - H (x, e • th)‖ ≤ C0 * e := by
      have h0 := hC0 e he_Icc (x, th) hxt_mem
      rw [norm_iteratedFDeriv_zero] at h0
      exact h0
    have hGH_eval : |G (x, e • th) w w - H (x, e • th) w w| ≤ C0 * e * ‖w‖ ^ 2 := by
      have := hbilin_le (G (x, e • th) - H (x, e • th))
      simpa [sub_apply] using this.trans (mul_le_mul_of_nonneg_right hGH_norm (sq_nonneg ‖w‖))
    refine ⟨le_trans (mul_nonneg hδ_pos.le (sq_nonneg _)) hH_lb, ?_⟩
    calc |G (x, e • th) w w - H (x, e • th) w w|
        ≤ C0 * e * ‖w‖ ^ 2 := hGH_eval
      _ = (C0 / δ) * e * (δ * ‖w‖ ^ 2) := by field_simp [hδ_pos.ne']
      _ ≤ (C0 / δ) * e * H (x, e • th) w w :=
          mul_le_mul_of_nonneg_left hH_lb (mul_nonneg (div_nonneg hC0_nn hδ_pos.le) he.1.le)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨0, 1, zero_lt_one, fun e _ x _ th _ a b => ?_⟩
    have h0 : ((a, e • b) : X × Y) = 0 := Subsingleton.elim _ _
    simp [h0]

import OMAStatements.S_mo_249813

theorem OMA.solution : type_of% @OMA.S_mo_249813.main := by
  intro n m X hX q p₀ f hagree
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  let p0fn : X → EuclideanSpace ℝ (Fin m) := fun x => WithLp.toLp 2 (fun j => MvPolynomial.eval x.1 (p₀ j))
  have hp0_cont : Continuous p0fn :=
    (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp
      (continuous_pi fun j => (MvPolynomial.continuous_eval (p₀ j)).comp continuous_subtype_val)
  have hdiff_cont : Continuous (fun x : X => ‖p0fn x - (f x).1‖) :=
    (hp0_cont.sub (continuous_subtype_val.comp f.continuous)).norm
  let qfn : X → ℝ := fun x => MvPolynomial.eval x.1 q
  have hq_cont : Continuous qfn := (MvPolynomial.continuous_eval q).comp continuous_subtype_val
  let K : Set X := {x : X | (1 : ℝ) / 2 ≤ ‖p0fn x - (f x).1‖}
  have hK_closed : IsClosed K := isClosed_le continuous_const hdiff_cont
  have hK_nz : ∀ x ∈ K, qfn x ≠ 0 := by
    intro x hx hq0
    have heq : p0fn x = (f x).1 := by
      ext j; exact (hagree x hq0 j).symm
    change (1 : ℝ) / 2 ≤ ‖p0fn x - (f x).1‖ at hx
    rw [heq, sub_self, norm_zero] at hx
    linarith
  have hK_comp : IsCompact K := hK_closed.isCompact
  obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, δ ≤ |qfn x| := by
    by_cases hne : K.Nonempty
    · obtain ⟨x₀, hx₀, hmin⟩ := hK_comp.exists_isMinOn hne hq_cont.abs.continuousOn
      exact ⟨|qfn x₀|, abs_pos.mpr (hK_nz x₀ hx₀), fun x hx => hmin hx⟩
    · exact ⟨1, by norm_num, fun x hx => absurd ⟨x, hx⟩ hne⟩
  let φ : X → ℝ := fun x => min 1 (|qfn x| / δ)
  have hφ_cont : Continuous φ := continuous_const.min (hq_cont.abs.div_const δ)
  have hφ_0 : ∀ x, 0 ≤ φ x := fun x => le_min (by norm_num) (by positivity)
  have hφ_1 : ∀ x, φ x ≤ 1 := fun x => min_le_left _ _
  have hφ_K : ∀ x ∈ K, φ x = 1 := fun x hx => min_eq_left ((one_le_div hδ_pos).mpr (hδ_le x hx))
  let hfun : Fin m → C(X, ℝ) := fun j =>
    ⟨fun x => if qfn x = 0 then 0 else φ x * ((f x).1 j - p0fn x j) / qfn x, by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : qfn x = 0
      · rw [Metric.continuousAt_iff]
        intro ε hε
        have hf0 : ((f x).1 j - p0fn x j) = 0 := by linarith [hagree x hx j]
        have hc : Continuous (fun y : X => (f y).1 j - p0fn y j) :=
          ((EuclideanSpace.proj j).continuous.comp (continuous_subtype_val.comp f.continuous)).sub
            ((EuclideanSpace.proj j).continuous.comp hp0_cont)
        obtain ⟨ρ, hρ, hρ_lt⟩ := Metric.continuousAt_iff.mp hc.continuousAt (ε * δ) (mul_pos hε hδ_pos)
        refine ⟨ρ, hρ, fun y hy => ?_⟩
        rw [Real.dist_eq, if_pos hx, sub_zero]
        by_cases hqy : qfn y = 0
        · simp [hqy, hε]
        · rw [if_neg hqy, abs_div, abs_mul, abs_of_nonneg (hφ_0 y)]
          have hφ_le : φ y ≤ |qfn y| / δ := min_le_right _ _
          have hbd : φ y * |(f y).1 j - p0fn y j| / |qfn y| ≤ |(f y).1 j - p0fn y j| / δ := by
            rw [div_le_div_iff₀ (abs_pos.mpr hqy) hδ_pos]
            calc φ y * |(f y).1 j - p0fn y j| * δ
                ≤ (|qfn y| / δ) * |(f y).1 j - p0fn y j| * δ := by
                  gcongr
              _ = |(f y).1 j - p0fn y j| * |qfn y| := by field_simp
          have hlt := hρ_lt hy
          rw [Real.dist_eq, hf0, sub_zero] at hlt
          exact lt_of_le_of_lt hbd ((div_lt_iff₀ hδ_pos).mpr hlt)
      · have hne : {y : X | qfn y ≠ 0} ∈ nhds x := (isOpen_ne.preimage hq_cont).mem_nhds hx
        have hc : ContinuousAt (fun y : X => φ y * ((f y).1 j - p0fn y j) / qfn y) x :=
          (hφ_cont.continuousAt.mul (((EuclideanSpace.proj j).continuous.comp (continuous_subtype_val.comp f.continuous)).sub
            ((EuclideanSpace.proj j).continuous.comp hp0_cont)).continuousAt).div hq_cont.continuousAt hx
        refine hc.congr ?_
        filter_upwards [hne] with y hy
        exact (if_neg hy).symm⟩
  obtain ⟨Mq, hMq_pos, hMq_ge⟩ : ∃ Mq : ℝ, 0 < Mq ∧ ∀ x : X, |qfn x| ≤ Mq := by
    by_cases hne : (Set.univ : Set X).Nonempty
    · obtain ⟨x₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn hne hq_cont.abs.continuousOn
      refine ⟨|qfn x₀| + 1, by positivity, fun x => ?_⟩
      have hmx : |qfn x| ≤ |qfn x₀| := hmax (Set.mem_univ x)
      linarith
    · exact ⟨1, by norm_num, fun x => absurd ⟨x, Set.mem_univ x⟩ hne⟩
  let coordMap : Fin n → C(X, ℝ) := fun i =>
    ⟨fun x : X => x.1 i, (continuous_apply i).comp continuous_subtype_val⟩
  let polyAlg : Subalgebra ℝ C(X, ℝ) := (MvPolynomial.aeval coordMap).range
  have hsep : polyAlg.SeparatesPoints := by
    intro x y hxy
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine ⟨coordMap i, ⟨MvPolynomial.aeval coordMap (MvPolynomial.X i),
      ⟨MvPolynomial.X i, rfl⟩, by simp [MvPolynomial.aeval_X]⟩, hi⟩
  have hdense : polyAlg.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints polyAlg hsep
  let η : ℝ := 1 / (2 * Mq * ((m : ℝ) + 1))
  have hη_pos : 0 < η := by positivity
  have happrox : ∀ j : Fin m, ∃ r : MvPolynomial (Fin n) ℝ,
      ∀ x : X, |MvPolynomial.eval x.1 r - hfun j x| < η := by
    intro j
    have hmem : hfun j ∈ closure (polyAlg : Set C(X, ℝ)) := by
      change hfun j ∈ polyAlg.topologicalClosure
      rw [hdense]; trivial
    obtain ⟨g, ⟨r, hr⟩, hdist⟩ := Metric.mem_closure_iff.mp hmem η hη_pos
    refine ⟨r, fun x => ?_⟩
    have hgx : g x = MvPolynomial.eval x.1 r := by
      rw [← hr]
      have : ∀ (p : MvPolynomial (Fin n) ℝ) (z : X),
          MvPolynomial.aeval coordMap p z = MvPolynomial.eval z.1 p := by
        intro p z
        induction p using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
        | mul_X p₁ i h₁ => simp [h₁, coordMap]
      exact this r x
    have h1 : dist (hfun j x) (g x) ≤ dist (hfun j) g := ContinuousMap.dist_apply_le_dist x
    rw [← hgx, ← Real.dist_eq, dist_comm]
    exact lt_of_le_of_lt h1 hdist
  choose r hr using happrox
  let P : Fin m → MvPolynomial (Fin n) ℝ := fun j => p₀ j + q * r j
  let V : X → EuclideanSpace ℝ (Fin m) := fun x => WithLp.toLp 2 (fun j => MvPolynomial.eval x.1 (P j))
  have hV_coord : ∀ x j, V x j = MvPolynomial.eval x.1 (P j) := fun _ _ => rfl
  have hV_close : ∀ x : X, ‖V x - (f x).1‖ < 1 := by
    intro x
    let W : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun j => p0fn x j + qfn x * hfun j x)
    have hW_sub : W - (f x).1 = (1 - φ x) • (p0fn x - (f x).1) := by
      ext j
      simp only [W, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hfun, ContinuousMap.coe_mk]
      by_cases hqx : qfn x = 0
      · simp [hqx, p0fn, hagree x hqx j]
      · rw [if_neg hqx, mul_div_cancel₀ _ hqx]; ring
    have hW_lt : ‖W - (f x).1‖ < (1 : ℝ) / 2 := by
      rw [hW_sub, norm_smul, Real.norm_of_nonneg (by linarith [hφ_1 x])]
      by_cases hxK : x ∈ K
      · rw [hφ_K x hxK]; norm_num
      · change ¬ (1 : ℝ) / 2 ≤ ‖p0fn x - (f x).1‖ at hxK
        push Not at hxK
        have h1 : 1 - φ x ≤ 1 := by linarith [hφ_0 x]
        calc (1 - φ x) * ‖p0fn x - (f x).1‖ ≤ 1 * ‖p0fn x - (f x).1‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ < 1 / 2 := by linarith
    have hVW_le : ‖V x - W‖ < (1 : ℝ) / 2 := by
      have hsq : ‖V x - W‖ ^ 2 = ∑ j : Fin m, (qfn x * (MvPolynomial.eval x.1 (r j) - hfun j x)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
        simp only [V, W, P, p0fn, qfn, PiLp.sub_apply, map_add, map_mul]
        ring
      have hterm : ∀ j : Fin m, |qfn x * (MvPolynomial.eval x.1 (r j) - hfun j x)| ≤ Mq * η := by
        intro j
        rw [abs_mul]
        exact mul_le_mul (hMq_ge x) (hr j x).le (abs_nonneg _) hMq_pos.le
      have hsq_le : ‖V x - W‖ ^ 2 ≤ (m : ℝ) * (Mq * η) ^ 2 := by
        rw [hsq]
        calc ∑ j : Fin m, (qfn x * (MvPolynomial.eval x.1 (r j) - hfun j x)) ^ 2
            ≤ ∑ _j : Fin m, (Mq * η) ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hterm j) 2
          _ = (m : ℝ) * (Mq * η) ^ 2 := by simp
      have hm_le : (m : ℝ) * (Mq * η) ^ 2 < ((1 : ℝ) / 2) ^ 2 := by
        have hMη : Mq * η = 1 / (2 * ((m : ℝ) + 1)) := by
          dsimp [η]; field_simp
        rw [hMη]
        have hden : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hm1 : (m : ℝ) < ((m : ℝ) + 1) ^ 2 := by nlinarith
        have : (m : ℝ) * (1 / (2 * ((m : ℝ) + 1))) ^ 2 = (m : ℝ) / (4 * ((m : ℝ) + 1) ^ 2) := by
          field_simp; ring
        rw [this, div_lt_iff₀ (by positivity)]
        nlinarith
      nlinarith [norm_nonneg (V x - W)]
    calc ‖V x - (f x).1‖ = ‖(V x - W) + (W - (f x).1)‖ := by abel_nf
      _ ≤ ‖V x - W‖ + ‖W - (f x).1‖ := norm_add_le _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add hVW_le hW_lt
      _ = 1 := by norm_num
  have hfnorm : ∀ x : X, ‖(f x).1‖ = 1 := fun x => by
    have h := (f x).2; simp only [Metric.mem_sphere, dist_zero_right] at h; exact h
  have hV_ne : ∀ x : X, V x ≠ 0 := by
    intro x h0
    have := hV_close x
    rw [h0, zero_sub, norm_neg, hfnorm x] at this
    norm_num at this
  have hlin_ne : ∀ (x : X) (t : Set.Icc (0 : ℝ) 1), (1 - t.1) • (f x).1 + t.1 • V x ≠ 0 := by
    intro x t h0
    have heq : (1 - t.1) • (f x).1 + t.1 • V x = (f x).1 + t.1 • (V x - (f x).1) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [heq] at h0
    have hfx : (f x).1 = -(t.1 • (V x - (f x).1)) := eq_neg_of_add_eq_zero_left h0
    have hnorm : 1 = t.1 * ‖V x - (f x).1‖ := by
      calc (1 : ℝ) = ‖(f x).1‖ := (hfnorm x).symm
        _ = ‖-(t.1 • (V x - (f x).1))‖ := congrArg norm hfx
        _ = ‖t.1 • (V x - (f x).1)‖ := norm_neg _
        _ = t.1 * ‖V x - (f x).1‖ := by rw [norm_smul, Real.norm_of_nonneg t.2.1]
    have : t.1 * ‖V x - (f x).1‖ < 1 := by
      calc t.1 * ‖V x - (f x).1‖ ≤ 1 * ‖V x - (f x).1‖ := mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg _)
        _ < 1 := by linarith [hV_close x]
    linarith
  have hV_cont : Continuous V :=
    (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp
      (continuous_pi fun j => (MvPolynomial.continuous_eval (P j)).comp continuous_subtype_val)
  let seg : X × Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin m) :=
    fun p => (1 - p.2.1) • (f p.1).1 + p.2.1 • V p.1
  have hseg_cont : Continuous seg :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
      (continuous_subtype_val.comp (f.continuous.comp continuous_fst))).add
      ((continuous_subtype_val.comp continuous_snd).smul (hV_cont.comp continuous_fst))
  have hnorm_mem : ∀ p : X × Set.Icc (0 : ℝ) 1,
      ‖seg p‖⁻¹ • seg p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    intro p
    simp only [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hlin_ne p.1 p.2))
  let H : C(X × Set.Icc (0 : ℝ) 1, Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    ⟨fun p => ⟨‖seg p‖⁻¹ • seg p, hnorm_mem p⟩,
    Continuous.subtype_mk (((hseg_cont.norm).inv₀ (fun p => norm_ne_zero_iff.mpr (hlin_ne p.1 p.2))).smul hseg_cont) hnorm_mem⟩
  refine ⟨P, V, H, hV_coord, fun x => ⟨hV_ne x, hV_close x⟩,
    fun x => Subtype.ext (by simp [H, seg, hfnorm x]),
    fun x => by simp [H, seg],
    fun x t hq0 => Subtype.ext (by
      have hVx : V x = (f x).1 := by
        ext j
        simp [V, P, map_add, map_mul, hq0, hagree x hq0 j]
      have hsegx : seg (x, t) = (f x).1 := by
        simp [seg, hVx, sub_smul, one_smul]
      simp [H, hsegx, hfnorm x])⟩

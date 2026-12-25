import OMAStatements.S_mo_46256

open OMA.S_mo_46256

private lemma dvd_of_bezout {N R x : ℤ} (hbez : ∃ u v : ℤ, u * N + v * R = 1)
    (hN : N ∣ x) (hR : R ∣ x) : R * N ∣ x := by
  obtain ⟨u, v, huv⟩ := hbez
  obtain ⟨a, ha⟩ := hN
  obtain ⟨b, hb⟩ := hR
  refine ⟨u * b + v * a, ?_⟩
  calc x = x * (u * N + v * R) := by rw [huv, mul_one]
    _ = u * x * N + v * x * R := by ring
    _ = u * (R * b) * N + v * (N * a) * R := by
      rw [show u * x * N = u * (R * b) * N by rw [hb],
          show v * x * R = v * (N * a) * R by rw [ha]]
    _ = R * N * (u * b + v * a) := by ring

private lemma coprime_cancel_left {N R y : ℤ} (hbez : ∃ u v : ℤ, u * N + v * R = 1)
    (h : N ∣ R * y) : N ∣ y := by
  obtain ⟨u, v, huv⟩ := hbez
  obtain ⟨a, ha⟩ := h
  refine ⟨u * y + v * a, ?_⟩
  calc y = y * (u * N + v * R) := by rw [huv, mul_one]
    _ = u * y * N + v * (R * y) := by ring
    _ = u * y * N + v * (N * a) := by rw [ha]
    _ = N * (u * y + v * a) := by ring

theorem OMA.solution : type_of% @OMA.S_mo_46256.main := by
  intro R N N' hR hN hNN'
  have hRpos : 0 < R := by omega
  have hNpos : 0 < N := by omega
  have hRNpos : 0 < R * N := mul_pos hRpos hNpos
  have hdvd_inv : R ∣ N * N' + 1 := by
    obtain ⟨k, hk⟩ := hNN'.symm.dvd
    refine ⟨k, ?_⟩
    linarith
  have hbez : ∃ u v : ℤ, u * N + v * R = 1 := by
    obtain ⟨k, hk⟩ := hdvd_inv
    exact ⟨-N', k, by linarith⟩
  have hdiv : ∀ T : ℤ, R ∣ T + montQ R N' T * N := by
    intro T
    unfold montQ
    have hq_mod : R ∣ T * N' - (T * N') % R := by
      have := Int.emod_add_mul_ediv (T * N') R
      exact ⟨(T * N') / R, by linarith⟩
    obtain ⟨k, hk⟩ := hdvd_inv
    obtain ⟨m, hm⟩ := hq_mod
    refine ⟨T * k - m * N, ?_⟩
    have : T + (T * N') % R * N = T * (N * N' + 1) - (T * N' - (T * N') % R) * N := by ring
    rw [this, hk, hm]
    ring
  have hmul : ∀ T : ℤ, R * montRedc R N N' T = T + montQ R N' T * N := by
    intro T
    exact Int.mul_ediv_cancel' (hdiv T)
  have h1 : ∀ T : ℤ, R ∣ T + montQ R N' T * N ∧ R * montRedc R N N' T ≡ T [ZMOD N] := by
    intro T
    refine ⟨hdiv T, ?_⟩
    rw [hmul T]
    change (T + montQ R N' T * N) % N = T % N
    simp [Int.add_mul_emod_self_right]
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro T hT0 hT1
    have hq0 : 0 ≤ montQ R N' T := Int.emod_nonneg _ (ne_of_gt hRpos)
    have hq1 : montQ R N' T < R := Int.emod_lt_of_pos _ hRpos
    have hsum0 : 0 ≤ T + montQ R N' T * N := by positivity
    have hsum1 : T + montQ R N' T * N < 2 * N * R := by
      have h1' : montQ R N' T * N ≤ (R - 1) * N := by nlinarith
      nlinarith
    exact ⟨Int.ediv_nonneg hsum0 (le_of_lt hRpos), Int.ediv_lt_of_lt_mul hRpos hsum1⟩
  · refine ⟨0, N, le_refl 0, hRNpos, le_of_lt hNpos, ?_, ne_of_lt hNpos, ?_⟩
    · nlinarith
    · have h0 := (h1 0).2
      have hN' := (h1 N).2
      have hdvd_diff : N ∣ R * (montRedc R N N' 0 - montRedc R N N' N) := by
        have hmod : R * montRedc R N N' 0 ≡ R * montRedc R N N' N [ZMOD N] := by
          have : (0 : ℤ) ≡ N [ZMOD N] := by
            rw [Int.modEq_iff_dvd]
            exact ⟨1, by ring⟩
          exact h0.trans (this.trans hN'.symm)
        have h := hmod.symm.dvd
        convert h using 1
        ring
      have hc : N ∣ montRedc R N N' 0 - montRedc R N N' N :=
        coprime_cancel_left hbez hdvd_diff
      have hme : montRedc R N N' N ≡ montRedc R N N' 0 [ZMOD N] :=
        Int.modEq_iff_dvd.mpr hc
      exact hme.symm
  · intro T₁ T₂ hT₁0 hT₁1 hT₂0 hT₂1 hredc hq
    have hN_dvd : N ∣ T₁ - T₂ := by
      have hm1 := (h1 T₁).2
      have hm2 := (h1 T₂).2
      have hr_mod : montRedc R N N' T₁ ≡ montRedc R N N' T₂ [ZMOD N] := hredc
      have hmul_mod : R * montRedc R N N' T₁ ≡ R * montRedc R N N' T₂ [ZMOD N] :=
        Int.ModEq.mul_left R hr_mod
      have hT_mod : T₁ ≡ T₂ [ZMOD N] := hm1.symm.trans (hmul_mod.trans hm2)
      exact hT_mod.symm.dvd
    have hR_dvd : R ∣ T₁ - T₂ := by
      have hq' : T₁ * N' ≡ T₂ * N' [ZMOD R] := hq
      have hq_dvd : R ∣ (T₁ - T₂) * N' := by
        have h := hq'.symm.dvd
        convert h using 1
        ring
      obtain ⟨k, hk⟩ := hdvd_inv
      obtain ⟨m, hm⟩ := hq_dvd
      refine ⟨(T₁ - T₂) * k - m * N, ?_⟩
      calc T₁ - T₂ = (T₁ - T₂) * (N * N' + 1) - (T₁ - T₂) * N' * N := by ring
        _ = (T₁ - T₂) * (R * k) - (R * m) * N := by rw [hk, hm]
        _ = R * ((T₁ - T₂) * k - m * N) := by ring
    have hRN_dvd : R * N ∣ T₁ - T₂ := dvd_of_bezout hbez hN_dvd hR_dvd
    obtain ⟨c, hc⟩ := hRN_dvd
    have hc0 : c = 0 := by nlinarith
    rw [hc0, mul_zero] at hc
    linarith

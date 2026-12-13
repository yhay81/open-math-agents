import OMAStatements.S_mo_335668
import Mathlib

open OMA.S_mo_335668

private lemma hasFDeriv_chart (L r φ : ℝ) (hL : 0 < L) :
    HasFDerivAt (chart L)
      ((((1 / (2 * Real.sqrt (L ^ 2 + r ^ 2))) * (2 * r)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (((r • (-Real.sin φ • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
            Real.cos φ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((r • (Real.cos φ • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
            Real.sin φ • ContinuousLinearMap.fst ℝ ℝ ℝ))) (r, φ) := by
  have hpos : L ^ 2 + r ^ 2 ≠ 0 := by positivity
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => L ^ 2 + q.1 ^ 2)
      ((2 * r) • ContinuousLinearMap.fst ℝ ℝ ℝ) (r, φ) := by
    have := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (r, φ))).pow 2).const_add (L ^ 2)
    exact this.congr_fderiv (by ext; simp; ring)
  have hs := h1.sqrt hpos
  have hc : HasFDerivAt (fun q : ℝ × ℝ => q.1 * Real.cos q.2)
      ((r • (-Real.sin φ • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
            Real.cos φ • ContinuousLinearMap.fst ℝ ℝ ℝ) (r, φ) :=
    (hasFDerivAt_fst (p := (r, φ))).mul ((hasFDerivAt_snd (p := (r, φ))).cos)
  have hsn : HasFDerivAt (fun q : ℝ × ℝ => q.1 * Real.sin q.2)
      ((r • (Real.cos φ • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
            Real.sin φ • ContinuousLinearMap.fst ℝ ℝ ℝ) (r, φ) :=
    (hasFDerivAt_fst (p := (r, φ))).mul ((hasFDerivAt_snd (p := (r, φ))).sin)
  refine (hs.prodMk (hc.prodMk hsn)).congr_fderiv ?_
  ext <;> simp [smul_smul]

private lemma form (L r φ dr dφ : ℝ) (hL : 0 < L) :
    minkowski (fderiv ℝ (chart L) (r, φ) (dr, dφ)) =
      dr ^ 2 / (1 + r ^ 2 / L ^ 2) + r ^ 2 * dφ ^ 2 := by
  rw [(hasFDeriv_chart L r φ hL).fderiv]
  have hpos : 0 < L ^ 2 + r ^ 2 := by positivity
  have hs := Real.sq_sqrt hpos.le
  have hsne : Real.sqrt (L ^ 2 + r ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hL2 : L ^ 2 ≠ 0 := by positivity
  simp only [minkowski, ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  have hsc := Real.sin_sq_add_cos_sq φ
  have e1 : (1 / (2 * Real.sqrt (L ^ 2 + r ^ 2)) * (2 * r) * dr) ^ 2 =
      r ^ 2 * dr ^ 2 / (L ^ 2 + r ^ 2) := by
    field_simp
    rw [hs]
  have e2 : dr ^ 2 / (1 + r ^ 2 / L ^ 2) = L ^ 2 * dr ^ 2 / (L ^ 2 + r ^ 2) := by
    field_simp
  rw [e1, e2]
  field_simp
  linear_combination (L ^ 2 + r ^ 2) * (r ^ 2 * dφ ^ 2 + dr ^ 2) * hsc

theorem OMA.solution : type_of% @OMA.S_mo_335668.main := by
  intro L hL
  refine ⟨fun q => ?_, fun r φ dr dφ => form L r φ dr dφ hL, fun r φ dr dφ hr hne => ?_⟩
  · have hpos : 0 < L ^ 2 + q.1 ^ 2 := by positivity
    refine ⟨Real.sqrt_pos.2 hpos, ?_⟩
    simp only [chart]
    rw [Real.sq_sqrt hpos.le]
    linear_combination q.1 ^ 2 * (Real.sin_sq_add_cos_sq q.2).symm
  · rw [form L r φ dr dφ hL]
    have h1 : 0 < 1 + r ^ 2 / L ^ 2 := by positivity
    by_cases hdr : dr = 0
    · have hdφ : dφ ≠ 0 := by
        rintro rfl; exact hne (by simp [hdr])
      subst hdr
      have : 0 < r ^ 2 * dφ ^ 2 := by positivity
      simpa using this
    · have : 0 < dr ^ 2 / (1 + r ^ 2 / L ^ 2) := by positivity
      have : 0 ≤ r ^ 2 * dφ ^ 2 := by positivity
      linarith

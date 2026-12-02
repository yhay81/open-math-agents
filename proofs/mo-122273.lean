import OMAStatements.S_mo_122273

namespace DP10Tri

open MeasureTheory

def Lmap (P₁ P₂ : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight P₁ + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight P₂

theorem Lmap_apply (P₁ P₂ x : ℝ × ℝ) : Lmap P₁ P₂ x = x.1 • P₁ + x.2 • P₂ := by
  simp [Lmap]

theorem det_Lmap (P₁ P₂ : ℝ × ℝ) :
    LinearMap.det ((Lmap P₁ P₂ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
      P₁.1 * P₂.2 - P₁.2 * P₂.1 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Lmap]
  ring

def T0 : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1}

theorem image_T0 (P₁ P₂ : ℝ × ℝ) : Lmap P₁ P₂ '' T0 = OMA.S_mo_122273.triangle P₁ P₂ := by
  ext x
  simp only [Set.mem_image, T0, Set.mem_ofPred_eq, OMA.S_mo_122273.triangle, Lmap_apply]
  constructor
  · rintro ⟨⟨s, t⟩, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨s, t, h1, h2, h3, rfl⟩
  · rintro ⟨s, t, h1, h2, h3, rfl⟩
    exact ⟨⟨s, t⟩, ⟨h1, h2, h3⟩, rfl⟩

theorem T0_closed : IsClosed T0 := by
  apply IsClosed.inter (isClosed_le continuous_const continuous_fst)
  apply IsClosed.inter (isClosed_le continuous_const continuous_snd)
  exact isClosed_le (continuous_fst.add continuous_snd) continuous_const

theorem T0_meas : MeasurableSet T0 := T0_closed.measurableSet

theorem inner_int (A B C s : ℝ) :
    ∫ t in (0 : ℝ)..(1 - s), (A * s ^ 2 + B * s * t + C * t ^ 2) =
      A * s ^ 2 * (1 - s) + B * s * (1 - s) ^ 2 / 2 + C * (1 - s) ^ 3 / 3 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => A * s ^ 2 * t + B * s * t ^ 2 / 2 + C * t ^ 3 / 3)]
  · ring
  · intro t _
    have := ((((hasDerivAt_id t).const_mul (A * s ^ 2)).add
      (((hasDerivAt_id t).pow 2).const_mul (B * s / 2))).add
      (((hasDerivAt_id t).pow 3).const_mul (C / 3)))
    convert this using 1
    · ext u; simp; ring
    · simp; ring
  · apply Continuous.intervalIntegrable; fun_prop

theorem outer_int (A B C : ℝ) :
    ∫ s in (0 : ℝ)..1, (A * s ^ 2 * (1 - s) + B * s * (1 - s) ^ 2 / 2 + C * (1 - s) ^ 3 / 3) =
      A / 12 + B / 24 + C / 12 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => A * (s ^ 3 / 3 - s ^ 4 / 4) + B / 2 * (s ^ 2 / 2 - 2 * s ^ 3 / 3 + s ^ 4 / 4)
      - C / 12 * (1 - s) ^ 4)]
  · ring
  · intro s _
    have h1 := (((hasDerivAt_id s).pow 3).const_mul (1 / 3 : ℝ)).sub
      (((hasDerivAt_id s).pow 4).const_mul (1 / 4 : ℝ))
    have h2 := ((((hasDerivAt_id s).pow 2).const_mul (1 / 2 : ℝ)).sub
      (((hasDerivAt_id s).pow 3).const_mul (2 / 3 : ℝ))).add
      (((hasDerivAt_id s).pow 4).const_mul (1 / 4 : ℝ))
    have h3 := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).pow 4)
    have := ((h1.const_mul A).add (h2.const_mul (B / 2))).sub (h3.const_mul (C / 12))
    convert this using 1
    · ext u; simp; ring
    · simp; ring
  · apply Continuous.intervalIntegrable; fun_prop

theorem simplex (A B C : ℝ) :
    ∫ x in T0, (A * x.1 ^ 2 + B * x.1 * x.2 + C * x.2 ^ 2) = A / 12 + B / 24 + C / 12 := by
  have hcont : Continuous (fun x : ℝ × ℝ => A * x.1 ^ 2 + B * x.1 * x.2 + C * x.2 ^ 2) := by
    fun_prop
  have hcomp : IsCompact T0 := by
    apply ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset T0_closed
    rintro ⟨s, t⟩ ⟨h1, h2, h3⟩
    simp only [Set.mem_prod, Set.mem_Icc]
    refine ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩
  rw [← integral_indicator T0_meas, Measure.volume_eq_prod,
    integral_prod _ (by
      rw [← Measure.volume_eq_prod]
      exact (hcont.continuousOn.integrableOn_compact hcomp).integrable_indicator T0_meas)]
  have inner : ∀ s : ℝ, ∫ t, T0.indicator
      (fun x : ℝ × ℝ => A * x.1 ^ 2 + B * x.1 * x.2 + C * x.2 ^ 2) (s, t) =
      (Set.Icc (0 : ℝ) 1).indicator
        (fun s => A * s ^ 2 * (1 - s) + B * s * (1 - s) ^ 2 / 2 + C * (1 - s) ^ 3 / 3) s := by
    intro s
    by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hs]
      have e : (fun t => T0.indicator
          (fun x : ℝ × ℝ => A * x.1 ^ 2 + B * x.1 * x.2 + C * x.2 ^ 2) (s, t)) =
          (Set.Icc (0 : ℝ) (1 - s)).indicator (fun t => A * s ^ 2 + B * s * t + C * t ^ 2) := by
        funext t
        have : ((s, t) ∈ T0) ↔ t ∈ Set.Icc (0 : ℝ) (1 - s) := by
          simp only [T0, Set.mem_ofPred_eq, Set.mem_Icc]
          constructor
          · rintro ⟨_, h2, h3⟩; exact ⟨h2, by linarith⟩
          · rintro ⟨h2, h3⟩; exact ⟨hs.1, h2, by linarith⟩
        by_cases ht : t ∈ Set.Icc (0 : ℝ) (1 - s)
        · rw [Set.indicator_of_mem (this.mpr ht), Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem (mt this.mp ht), Set.indicator_of_notMem ht]
      rw [e, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [hs.2]), inner_int A B C s]
    · rw [Set.indicator_of_notMem hs]
      have e : (fun t => T0.indicator
          (fun x : ℝ × ℝ => A * x.1 ^ 2 + B * x.1 * x.2 + C * x.2 ^ 2) (s, t)) = fun _ => 0 := by
        funext t
        apply Set.indicator_of_notMem
        rintro ⟨h1, h2, h3⟩
        exact hs ⟨h1, by linarith⟩
      rw [e, integral_zero]
  simp_rw [inner]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, outer_int]

end DP10Tri

theorem OMA.solution : type_of% @OMA.S_mo_122273.main := by
  intro P₁ P₂
  rw [← DP10Tri.image_T0]
  by_cases h0 : P₁.1 * P₂.2 - P₁.2 * P₂.1 = 0
  · have hnull : MeasureTheory.volume (DP10Tri.Lmap P₁ P₂ '' DP10Tri.T0) = 0 := by
      rw [MeasureTheory.Measure.addHaar_image_continuousLinearMap, DP10Tri.det_Lmap, h0]
      simp
    rw [MeasureTheory.setIntegral_measure_zero _ hnull, h0]
    simp
  · have hinj : Function.Injective (DP10Tri.Lmap P₁ P₂) := by
      intro x y hxy
      simp only [DP10Tri.Lmap_apply, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] at hxy
      obtain ⟨e1, e2⟩ := hxy
      have k1 : (P₁.1 * P₂.2 - P₁.2 * P₂.1) * (x.1 - y.1) = 0 := by
        linear_combination P₂.2 * e1 - P₂.1 * e2
      have k2 : (P₁.1 * P₂.2 - P₁.2 * P₂.1) * (x.2 - y.2) = 0 := by
        linear_combination P₁.1 * e2 - P₁.2 * e1
      rcases mul_eq_zero.mp k1 with h | h
      · exact absurd h h0
      rcases mul_eq_zero.mp k2 with h' | h'
      · exact absurd h' h0
      exact Prod.ext (by linarith) (by linarith)
    rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul MeasureTheory.volume
      DP10Tri.T0_meas (fun x _ => (DP10Tri.Lmap P₁ P₂).hasFDerivAt.hasFDerivWithinAt)
      hinj.injOn]
    have hdet : (DP10Tri.Lmap P₁ P₂).det = P₁.1 * P₂.2 - P₁.2 * P₂.1 := DP10Tri.det_Lmap P₁ P₂
    simp only [hdet, smul_eq_mul]
    have hc : ∀ x : ℝ × ℝ, ((DP10Tri.Lmap P₁ P₂ x).1 ^ 2 + (DP10Tri.Lmap P₁ P₂ x).2 ^ 2) =
        (P₁.1 ^ 2 + P₁.2 ^ 2) * x.1 ^ 2 + (2 * (P₁.1 * P₂.1 + P₁.2 * P₂.2)) * x.1 * x.2 +
          (P₂.1 ^ 2 + P₂.2 ^ 2) * x.2 ^ 2 := by
      intro x
      simp only [DP10Tri.Lmap_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      ring
    simp only [hc]
    rw [MeasureTheory.integral_const_mul, DP10Tri.simplex]
    ring

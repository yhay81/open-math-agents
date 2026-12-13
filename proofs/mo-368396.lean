import OMAStatements.S_mo_368396
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368396.main) := by
  intro hmain
  let E : (ℝ → ℝ) → (ℝ → ℝ) := fun u => Set.indicator (Set.Ioo (0 : ℝ) 1) u
  have hext : ∀ (u : ℝ → ℝ) (x : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 → E u x = u x :=
    fun u x hx => Set.indicator_of_mem hx u
  have hint_eq : ∀ (φ : ℝ → ℝ), Differentiable ℝ φ → Continuous (deriv φ) →
      (∫ x : ℝ, E (fun _ => 1) x * deriv φ x) = φ 1 - φ 0 := by
    intro φ hdiff hcont
    have hfun : (fun x : ℝ => E (fun _ => 1) x * deriv φ x) =
        Set.indicator (Set.Ioo (0 : ℝ) 1) (deriv φ) := by
      funext x
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
      · simp [E, hx]
      · simp [E, hx]
    rw [hfun, integral_indicator measurableSet_Ioo]
    have hIoo : (∫ x in Set.Ioo (0 : ℝ) 1, deriv φ x) = ∫ x in Set.Ioc (0 : ℝ) 1, deriv φ x :=
      setIntegral_congr_set Ioo_ae_eq_Ioc
    rw [hIoo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact intervalIntegral.integral_deriv_eq_sub (fun x _ => hdiff x)
      (hcont.intervalIntegrable 0 1)
  have hbv : ∃ M : ℝ, ∀ (φ : ℝ → ℝ),
      Differentiable ℝ φ → Continuous (deriv φ) → (∀ x : ℝ, |φ x| ≤ 1) →
      |∫ x : ℝ, E (fun _ => 1) x * deriv φ x| ≤ M := by
    refine ⟨2, fun φ hdiff hcont hbd => ?_⟩
    rw [hint_eq φ hdiff hcont]
    have h1 := hbd 1
    have h0 := hbd 0
    have htri : |φ 1 - φ 0| ≤ |φ 1| + |φ 0| := abs_sub (φ 1) (φ 0)
    linarith
  let φ0 : ℝ → ℝ := fun x => -Real.cos (Real.pi * x)
  have hderiv0 : ∀ x : ℝ, HasDerivAt φ0 (Real.pi * Real.sin (Real.pi * x)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    have h2 : HasDerivAt (fun t : ℝ => Real.cos (Real.pi * t))
        (-Real.sin (Real.pi * x) * Real.pi) x := h1.cos
    have h3 : HasDerivAt φ0 (-(-Real.sin (Real.pi * x) * Real.pi)) x := h2.neg
    rw [neg_mul, neg_neg, mul_comm] at h3
    exact h3
  have hdiff0 : Differentiable ℝ φ0 := fun x => (hderiv0 x).differentiableAt
  have hcont0 : Continuous (deriv φ0) := by
    have heq : deriv φ0 = fun x => Real.pi * Real.sin (Real.pi * x) := by
      funext x
      exact (hderiv0 x).deriv
    rw [heq]
    exact continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hbd0 : ∀ x : ℝ, |φ0 x| ≤ 1 := by
    intro x
    dsimp only [φ0]
    rw [abs_neg]
    exact Real.abs_cos_le_one (Real.pi * x)
  have hzero := hmain E hext hbv φ0 hdiff0 hcont0 hbd0
  rw [hint_eq φ0 hdiff0 hcont0] at hzero
  have hval : φ0 1 - φ0 0 = 2 := by
    dsimp only [φ0]
    simp [Real.cos_pi, Real.cos_zero]
    norm_num
  rw [hval] at hzero
  norm_num at hzero

import OMAStatements.S_mo_486889
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

private lemma not_pos_of_ode (f : ℝ → ℝ) (hf : ∀ x : ℝ, HasDerivAt f (-(f x) ^ 2) x)
    (x₀ : ℝ) (hpos : 0 < f x₀) : False := by
  have hanti : Antitone f := by
    refine antitone_of_deriv_nonpos (fun x => (hf x).differentiableAt) fun x => ?_
    rw [(hf x).deriv]
    nlinarith [sq_nonneg (f x)]
  let a : ℝ := x₀ - (f x₀)⁻¹
  have hab : a < x₀ := by
    have hinv : 0 < (f x₀)⁻¹ := inv_pos.mpr hpos
    linarith
  let h : ℝ → ℝ := fun x => (f x)⁻¹ - x
  have hderiv : ∀ x ∈ Set.Icc a x₀, HasDerivAt h 0 x := by
    intro x hx
    have hfx_pos : 0 < f x := lt_of_lt_of_le hpos (hanti hx.2)
    have hfx_ne : f x ≠ 0 := hfx_pos.ne'
    have h1 : HasDerivAt (fun t => (f t)⁻¹) (-(-(f x) ^ 2) / (f x) ^ 2) x :=
      (hf x).fun_inv hfx_ne
    have h2 : HasDerivAt (fun t => (f t)⁻¹) 1 x := by
      have hval : -(-(f x) ^ 2) / (f x) ^ 2 = 1 := by
        field_simp [hfx_ne]
      rwa [hval] at h1
    have h3 : HasDerivAt h (1 - 1) x := h2.sub (hasDerivAt_id x)
    simpa using h3
  have hcont : ContinuousOn h (Set.Icc a x₀) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h (fun _ => 0) hab hcont
    (fun x hx => hderiv x ⟨hx.1.le, hx.2.le⟩)
  have hsub : h x₀ - h a = 0 := by
    have hne : x₀ - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    exact (div_eq_zero_iff.mp hslope.symm).resolve_right hne
  have hfa_inv : (f a)⁻¹ = 0 := by
    simp only [h, a] at hsub
    linarith
  have hfa_pos : 0 < f a := lt_of_lt_of_le hpos (hanti hab.le)
  exact (inv_pos.mpr hfa_pos).ne' hfa_inv

theorem OMA.solution : type_of% @OMA.S_mo_486889.main := by
  intro f hf x₀
  rcases lt_trichotomy (f x₀) 0 with hneg | hzero | hpos
  · exfalso
    let g : ℝ → ℝ := fun x => -f (-x)
    have hg : ∀ x : ℝ, HasDerivAt g (-(g x) ^ 2) x := by
      intro x
      have h1 : HasDerivAt (fun t => f (-t)) (-(f (-x)) ^ 2 * (-1)) x :=
        (hf (-x)).comp x (hasDerivAt_neg x)
      have h2 : HasDerivAt g (-(-(f (-x)) ^ 2 * (-1))) x := h1.neg
      have hval : -(-(f (-x)) ^ 2 * (-1)) = -(g x) ^ 2 := by
        simp only [g]
        ring
      rwa [hval] at h2
    exact not_pos_of_ode g hg (-x₀) (by simp [g, hneg])
  · exact hzero
  · exact False.elim (not_pos_of_ode f hf x₀ hpos)

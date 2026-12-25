import OMAStatements.S_mo_326397
import Mathlib

namespace OMA.P_mo_326397

open OMA.S_mo_326397

lemma poisson_int (ε a : ℝ) (hε : 0 < ε) :
    ∫ t in (-a)..a, poissonK ε t = (2 / Real.pi) * Real.arctan (a / ε) := by
  have hεne : ε ≠ 0 := ne_of_gt hε
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  let F : ℝ → ℝ := fun t => (1 / Real.pi) * Real.arctan (t / ε)
  have hderiv : ∀ t ∈ Set.uIcc (-a) a, HasDerivAt F (poissonK ε t) t := by
    intro t _
    have hdiv : HasDerivAt (fun s : ℝ => s / ε) (1 / ε) t := (hasDerivAt_id t).div_const ε
    have hatan := hdiv.arctan
    have hm := hatan.const_mul (1 / Real.pi)
    refine hm.congr_deriv ?_
    unfold poissonK
    have hd : t ^ 2 + ε ^ 2 ≠ 0 := by positivity
    have hd' : 1 + (t / ε) ^ 2 ≠ 0 := by positivity
    field_simp [hεne, hpi, hd, hd']
    ring
  have hcont : Continuous (poissonK ε) := by
    unfold poissonK
    refine continuous_const.div (continuous_const.mul ((continuous_pow 2).add continuous_const)) ?_
    intro t; positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp only [F, neg_div, Real.arctan_neg]
  ring

end OMA.P_mo_326397

open OMA.P_mo_326397 OMA.S_mo_326397 in
theorem OMA.solution : type_of% @OMA.S_mo_326397.main := by
  intro x ε a δ
  refine ⟨?_, ?_, ?_, fun hε => poisson_int ε a hε, ?_, ?_⟩
  · intro hε
    have hd : ((x : ℂ) + Complex.I * (ε : ℂ)) ≠ 0 := by
      intro h0
      have := congr_arg Complex.im h0
      simp at this; linarith
    have hd' : ((x : ℂ) - Complex.I * (ε : ℂ)) ≠ 0 := by
      intro h0
      have := congr_arg Complex.im h0
      simp at this; linarith
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
    have hprod : ((x : ℂ) + Complex.I * (ε : ℂ)) * ((x : ℂ) - Complex.I * (ε : ℂ)) =
        ((x ^ 2 + ε ^ 2 : ℝ) : ℂ) := by
      push_cast
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -(ε : ℂ) ^ 2 * hI
    have hden : ((x ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hden' : (x : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by push_cast at hden; exact hden
    unfold poissonK
    push_cast
    rw [div_sub_div 1 1 hd hd', hprod]
    push_cast
    field_simp [hpi, hden', Complex.I_ne_zero]
    ring
  · intro hε
    have hd : ((x : ℂ) + Complex.I * (ε : ℂ)) ≠ 0 := by
      intro h0
      have := congr_arg Complex.im h0
      simp at this; linarith
    have hd' : ((x : ℂ) - Complex.I * (ε : ℂ)) ≠ 0 := by
      intro h0
      have := congr_arg Complex.im h0
      simp at this; linarith
    have hprod : ((x : ℂ) + Complex.I * (ε : ℂ)) * ((x : ℂ) - Complex.I * (ε : ℂ)) =
        ((x ^ 2 + ε ^ 2 : ℝ) : ℂ) := by
      push_cast
      linear_combination -(ε : ℂ) ^ 2 * Complex.I_mul_I
    have hden : ((x ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hden' : (x : ℂ) ^ 2 + (ε : ℂ) ^ 2 ≠ 0 := by push_cast at hden; exact hden
    push_cast
    rw [div_add_div 1 1 hd hd', hprod]
    push_cast
    field_simp [hden']
    ring
  · intro hε
    exact ⟨by unfold poissonK; positivity, by unfold poissonK; ring⟩
  · intro hε
    have hfun : (fun b : ℝ => ∫ t in (-b)..b, poissonK ε t) =
        fun b : ℝ => (2 / Real.pi) * Real.arctan (b / ε) :=
      funext fun b => poisson_int ε b hε
    rw [hfun]
    have hdiv : Filter.Tendsto (fun b : ℝ => b / ε) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const hε Filter.tendsto_id
    have hatan : Filter.Tendsto (fun b : ℝ => Real.arctan (b / ε)) Filter.atTop (nhds (Real.pi / 2)) :=
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hdiv
    have hm := hatan.const_mul (2 / Real.pi)
    have h1 : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [ne_of_gt Real.pi_pos]
    rwa [h1] at hm
  · intro hε hδ hle
    have hsq : δ ^ 2 ≤ x ^ 2 := by
      have := mul_self_le_mul_self (le_of_lt hδ) hle
      rwa [← sq, ← sq, sq_abs] at this
    unfold poissonK
    exact div_le_div_of_nonneg_left (le_of_lt hε) (by positivity) (by
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith)

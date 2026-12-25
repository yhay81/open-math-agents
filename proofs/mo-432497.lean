import OMAStatements.S_mo_432497
import Mathlib

namespace OMA.S_mo_432497.Proof

theorem solution :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (U : Set E) (f : E → ℂ) (c : E),
      IsOpen U → IsPreconnected U → DifferentiableOn ℂ f U → (∀ z ∈ U, 0 ≤ (f z).re) →
        c ∈ U → (f c).re = 0 → ∀ z ∈ U, f z = f c) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) (U : Set E) (φ : E → (Fin n → ℂ)) (c : E),
      IsOpen U → IsPreconnected U → DifferentiableOn ℂ φ U → (∀ z ∈ U, ∀ i, 0 ≤ (φ z i).re) →
        c ∈ U → ∀ i, (φ c i).re = 0 →
          (∀ z ∈ U, φ z i = φ c i) ∧ φ c ∉ interior (φ '' U)) := by
  have h1 : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (U : Set E) (f : E → ℂ) (c : E),
      IsOpen U → IsPreconnected U → DifferentiableOn ℂ f U → (∀ z ∈ U, 0 ≤ (f z).re) →
        c ∈ U → (f c).re = 0 → ∀ z ∈ U, f z = f c := by
    intro E _ _ U f c hopen hconn hdiff hre hcU hcre z hzU
    let shift : ℂ := ((f c).im : ℂ) * Complex.I
    have hfc : f c = shift := by
      apply Complex.ext
      · simp [shift, hcre]
      · simp [shift]
    let g : E → ℂ := fun w => (f w - shift + 1)⁻¹
    have hne : ∀ w ∈ U, f w - shift + 1 ≠ 0 := by
      intro w hw h0
      have hre0 := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.zero_re,
        shift, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero] at hre0
      linarith [hre w hw]
    have hg_diff : DifferentiableOn ℂ g U :=
      ((hdiff.sub_const shift).add_const 1).inv hne
    have hgc : g c = 1 := by
      simp [g, hfc]
    have hg_max : IsMaxOn (norm ∘ g) U c := by
      intro w hw
      change ‖(f w - shift + 1)⁻¹‖ ≤ ‖g c‖
      rw [hgc, norm_one, norm_inv]
      have hre_ge : 1 ≤ (f w - shift + 1).re := by
        simp only [Complex.add_re, Complex.sub_re, Complex.one_re,
          shift, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero]
        linarith [hre w hw]
      have hnorm_ge : 1 ≤ ‖f w - shift + 1‖ :=
        le_trans hre_ge (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
      exact inv_le_one_of_one_le₀ hnorm_ge
    have hg_eq : g z = g c :=
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hconn hopen hg_diff hcU hg_max hzU
    rw [hgc] at hg_eq
    have hz1 : f z - shift + 1 = 1 := inv_eq_one.1 hg_eq
    rw [hfc]
    linear_combination hz1
  refine ⟨h1, ?_⟩
  intro E _ _ n U φ c hopen hconn hdiff hre hcU i hcre
  have hfi_diff : DifferentiableOn ℂ (fun z => φ z i) U := by
    intro z hz
    exact ((differentiableWithinAt_pi.1 (hdiff z hz)) i)
  refine ⟨h1 E U (fun z => φ z i) c hopen hconn hfi_diff (fun z hz => hre z hz i) hcU hcre, ?_⟩
  intro hint
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  obtain ⟨ε, hε, hball⟩ := hint
  let w : Fin n → ℂ := Function.update (φ c) i (φ c i - (ε / 2 : ℂ))
  have hw_mem : w ∈ Metric.ball (φ c) ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [w, Function.update_self, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      have : ‖(ε / 2 : ℂ)‖ = ε / 2 := by
        rw [show (ε / 2 : ℂ) = ((ε / 2 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · simp [w, hj, hε]
  obtain ⟨z, hzU, hzw⟩ := hball hw_mem
  have hzi : φ z i = φ c i - (ε / 2 : ℂ) := by
    have := congrFun hzw i
    simpa [w] using this
  have hrei := hre z hzU i
  rw [hzi] at hrei
  simp only [Complex.sub_re, hcre, zero_sub] at hrei
  have hre_half : ((ε / 2 : ℂ)).re = ε / 2 := by
    rw [show (ε / 2 : ℂ) = ((ε / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  linarith

end OMA.S_mo_432497.Proof

theorem OMA.solution : type_of% @OMA.S_mo_432497.main :=
  OMA.S_mo_432497.Proof.solution

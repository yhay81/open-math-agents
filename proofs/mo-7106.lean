import OMAStatements.S_mo_7106
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

theorem OMA.solution : type_of% @OMA.S_mo_7106.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro w
    have hderiv : HasStrictDerivAt Complex.exp (Complex.exp w) w :=
      Complex.hasStrictDerivAt_exp w
    have hne : Complex.exp w ≠ 0 := Complex.exp_ne_zero w
    let e := (hderiv.hasStrictFDerivAt_equiv hne).toOpenPartialHomeomorph Complex.exp
    refine ⟨e, ?_, rfl⟩
    exact (hderiv.hasStrictFDerivAt_equiv hne).mem_toOpenPartialHomeomorph_source
  · intro w
    have hderiv : HasStrictDerivAt Complex.exp (Complex.exp w) w :=
      Complex.hasStrictDerivAt_exp w
    have hne : Complex.exp w ≠ 0 := Complex.exp_ne_zero w
    have hf := hderiv.hasStrictFDerivAt_equiv hne
    let e := hf.toOpenPartialHomeomorph Complex.exp
    have hw : w ∈ e.source := hf.mem_toOpenPartialHomeomorph_source
    have hexpw : Complex.exp w ∈ e.target := e.map_source hw
    refine ⟨e.target, e.symm, e.open_target, hexpw, ?_, ?_, ?_⟩
    · exact e.left_inv hw
    · intro z hz
      exact e.right_inv hz
    · intro z hz
      have hsz : Complex.exp (e.symm z) = z := e.right_inv hz
      have hz_ne : z ≠ 0 := hsz ▸ Complex.exp_ne_zero (e.symm z)
      have hcont : ContinuousAt e.symm z := e.symm.continuousAt hz
      have hinv : ∀ᶠ y in nhds z, Complex.exp (e.symm y) = y :=
        Filter.eventually_of_mem (e.open_target.mem_nhds hz) fun y hy => e.right_inv hy
      have hexp_d : HasDerivAt Complex.exp z (e.symm z) := by
        simpa [hsz] using Complex.hasDerivAt_exp (e.symm z)
      have hsd : HasDerivAt e.symm z⁻¹ z :=
        hexp_d.of_local_left_inverse hcont hz_ne hinv
      refine ⟨hsd, ?_⟩
      rw [hsd.deriv, mul_inv_cancel₀ hz_ne]
  · intro w
    refine ⟨w + 2 * Real.pi * Complex.I, ?_, ?_⟩
    · intro h
      have h0 : (2 : ℂ) * Real.pi * Complex.I = 0 := by
        simpa using sub_eq_zero.2 h
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      exact mul_ne_zero (mul_ne_zero h2 hpi) hI h0
    · rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

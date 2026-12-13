import OMAStatements.S_mo_435883
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_435883.main := by
  constructor
  · intro n φ u x j hφ hu
    constructor
    · rw [norm_mul]
      have harg : -Complex.I * (φ x : ℂ) = (-(φ x) : ℝ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul]
    · set fφ : ℝ → ℝ := fun t => φ (Function.update x j t)
      set fu : ℝ → ℂ := fun t => u (Function.update x j t)
      have hfφ_val : fφ (x j) = φ x := by simp [fφ]
      have hfu_val : fu (x j) = u x := by simp [fu]
      have hd_φ : HasDerivAt (fun t : ℝ => (fφ t : ℂ)) ((deriv fφ (x j) : ℝ) : ℂ) (x j) :=
        hφ.hasDerivAt.ofReal_comp
      have hd_arg : HasDerivAt (fun t : ℝ => Complex.I * (fφ t : ℂ))
          (Complex.I * ((deriv fφ (x j) : ℝ) : ℂ)) (x j) :=
        hd_φ.const_mul Complex.I
      have hd_exp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (fφ t : ℂ)))
          (Complex.exp (Complex.I * (fφ (x j) : ℂ)) * (Complex.I * ((deriv fφ (x j) : ℝ) : ℂ))) (x j) :=
        hd_arg.cexp
      have hd_prod : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (fφ t : ℂ)) * fu t)
          ((Complex.exp (Complex.I * (fφ (x j) : ℂ)) * (Complex.I * ((deriv fφ (x j) : ℝ) : ℂ))) * fu (x j) +
            Complex.exp (Complex.I * (fφ (x j) : ℂ)) * deriv fu (x j)) (x j) :=
        hd_exp.mul hu.hasDerivAt
      rw [hd_prod.deriv, hfφ_val, hfu_val]
      have hexp_cancel : Complex.exp (-Complex.I * (φ x : ℂ)) * Complex.exp (Complex.I * (φ x : ℂ)) = 1 := by
        rw [← Complex.exp_add]
        have hzero : -Complex.I * (φ x : ℂ) + Complex.I * (φ x : ℂ) = 0 := by ring
        rw [hzero, Complex.exp_zero]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc
        Complex.exp (-Complex.I * (φ x : ℂ)) *
            (-Complex.I *
              (Complex.exp (Complex.I * (φ x : ℂ)) * (Complex.I * ((deriv fφ (x j) : ℝ) : ℂ)) * u x +
                Complex.exp (Complex.I * (φ x : ℂ)) * deriv fu (x j)))
            = (Complex.exp (-Complex.I * (φ x : ℂ)) * Complex.exp (Complex.I * (φ x : ℂ))) *
                (-(Complex.I * Complex.I) * ((deriv fφ (x j) : ℝ) : ℂ) * u x -
                  Complex.I * deriv fu (x j)) := by ring
        _ = -Complex.I * deriv fu (x j) + ((deriv fφ (x j) : ℝ) : ℂ) * u x := by
            rw [hexp_cancel, hI2]; ring
        _ = -Complex.I * deriv fu (x j) +
              deriv (fun t => (φ (Function.update x j t) : ℂ)) (x j) * u x := by
            rw [hd_φ.deriv]
  · intro H _ _ U M_f G hcomm
    have hconj : M_f.comp (U.toLinearIsometry.toContinuousLinearMap.comp
          (G.comp U.symm.toLinearIsometry.toContinuousLinearMap)) =
        U.toLinearIsometry.toContinuousLinearMap.comp
          ((M_f.comp G).comp U.symm.toLinearIsometry.toContinuousLinearMap) := by
      ext v
      have hv := congr_arg (fun T : H →L[ℂ] H => T (G (U.symm v))) hcomm
      simpa [ContinuousLinearMap.comp_apply] using hv
    constructor
    · rw [hconj, LinearIsometry.norm_toContinuousLinearMap_comp]
      set T : H →L[ℂ] H := M_f.comp G
      apply le_antisymm
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) (fun v => ?_)
        simpa [ContinuousLinearMap.comp_apply] using T.le_opNorm (U.symm v)
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun v => ?_)
        have h := (T.comp U.symm.toLinearIsometry.toContinuousLinearMap).le_opNorm (U v)
        simpa [ContinuousLinearMap.comp_apply] using h
    · intro v
      rw [hconj]
      simp [ContinuousLinearMap.comp_apply]

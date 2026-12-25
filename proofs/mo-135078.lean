import OMAStatements.S_mo_135078
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_135078.main := by
  refine ⟨?_, ?_⟩
  · intro a ha T
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun x : ℝ => Complex.exp (a * (x : ℂ)) / a) (Complex.exp (a * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ => a * (x : ℂ)) a t := by
        simpa using h1.const_mul a
      have h3 : HasDerivAt (fun x : ℝ => Complex.exp (a * (x : ℂ))) (Complex.exp (a * (t : ℂ)) * a) t :=
        h2.cexp
      have h4 := h3.div_const a
      simpa [mul_div_cancel_right₀ _ ha] using h4
    have hc : Continuous (fun t : ℝ => Complex.exp (a * (t : ℂ))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 T)]
    simp [sub_div]
  · intro T
    simp

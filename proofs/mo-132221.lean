import OMAStatements.S_mo_132221

open MeasureTheory OMA.S_mo_132221

theorem OMA.solution : type_of% @OMA.S_mo_132221.main := by
  intro G X _ P _ act
  refine ⟨fun c x => ?_, fun f hf x => ?_, fun f C hC hf x => ?_, fun f₁ f₂ a b x h₁ h₂ => ?_⟩
  · simp [transferOp]
  · exact integral_nonneg fun g => hf (act g x)
  · have h : ‖∫ g, f (act g x) ∂P‖ ≤ C * P.real Set.univ :=
      norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun g => by
        simpa [Real.norm_eq_abs] using hf (act g x))
    simpa [transferOp, Real.norm_eq_abs, Measure.real] using h
  · unfold transferOp
    rw [integral_add (h₁.const_mul a) (h₂.const_mul b), integral_const_mul, integral_const_mul]

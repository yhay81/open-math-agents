import OMAStatements.S_mo_53362

open OMA.S_mo_53362

theorem OMA.solution : type_of% @OMA.S_mo_53362.main := by
  intro K L₁ L₂ _ _ _ _ _ _ _
  refine ⟨⟨IsAlgClosure.equiv K L₁ L₂⟩, ?_⟩
  intro φ ψ
  refine ⟨φ.symm.trans ψ, fun σ => ?_⟩
  ext x
  change ψ (σ (ψ.symm x)) = ψ (φ.symm (φ (σ (φ.symm (φ (ψ.symm x))))))
  simp

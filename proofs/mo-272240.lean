import OMAStatements.S_mo_272240

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_272240.main := by
  intro Γ X _ _ _ _ M rep ν ν' hν_prob hν'_prob hnorm hequiv hunique hν_supp hν_rep hν_noninv
    hν'_supp hν'_inv hclosed
  have hν'_rep : rep ν' = fun _ => 1 := by
    funext γ
    have h1 : rep (ν'.map (fun x => γ • x)) γ = rep ν' (γ⁻¹ * γ) := hequiv γ ν' γ
    rw [hν'_inv γ, inv_mul_cancel, hnorm ν' hν'_prob] at h1
    exact h1
  have hν'_suppM : ν' Mᶜ = 0 := by
    rwa [hclosed.closure_eq] at hν'_supp
  have heq : ν = ν' := hunique ν ν' hν_prob hν'_prob hν_supp hν'_suppM (hν_rep.trans hν'_rep.symm)
  obtain ⟨g, hg⟩ := hν_noninv
  exact hg (by rw [heq, hν'_inv g])

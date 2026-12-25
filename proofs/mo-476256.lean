import OMAStatements.S_mo_476256
import Mathlib

open OMA.S_mo_476256

theorem OMA.solution : type_of% @OMA.S_mo_476256.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X f hderiv
    refine ⟨fun x => f (x, 0), ?_, ?_⟩
    · intro x t
      have hdiff : Differentiable ℝ (fun t' => f (x, t')) :=
        fun t' => (hderiv x t').differentiableAt
      have hd0 : ∀ t' : ℝ, deriv (fun s => f (x, s)) t' = 0 :=
        fun t' => (hderiv x t').deriv
      exact is_const_of_deriv_eq_zero hdiff hd0 t 0
    · intro h hh
      funext x
      exact (hh x 0).symm
  · intro X h x t
    exact hasDerivAt_const t (h x)
  · intro X α s hlc
    refine ⟨fun x => s (x, 0), ?_, ?_⟩
    · intro x t
      exact (hlc x).apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ t) (Set.mem_univ 0)
    · intro h hh
      funext x
      exact (hh x 0).symm
  · intro X F res _ _ hbij U I J hI hIc hJ hJc
    let eI : F (U ×ˢ Set.univ) ≃ F (U ×ˢ I) := Equiv.ofBijective _ (hbij U I hI hIc)
    let eJ : F (U ×ˢ Set.univ) ≃ F (U ×ˢ J) := Equiv.ofBijective _ (hbij U J hJ hJc)
    exact ⟨⟨eI.symm⟩, ⟨eI.symm.trans eJ⟩⟩

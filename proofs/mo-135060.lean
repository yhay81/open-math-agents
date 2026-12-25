import OMAStatements.S_mo_135060
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_135060.main := by
  intro R M _ _ _ D₁ D₂
  dsimp only
  constructor
  · constructor
    · intro h0
      ext m
      have hm : D₁ (D₂ m) - D₂ (D₁ m) = 0 := congrArg (fun f : M →ₗ[R] M ↦ f m) h0
      exact sub_eq_zero.mp hm
    · intro hcomm
      ext m
      change D₁ (D₂ m) - D₂ (D₁ m) = 0
      have hm : D₁ (D₂ m) = D₂ (D₁ m) := congrArg (fun f : M →ₗ[R] M ↦ f m) hcomm
      rw [hm, sub_self]
  · intro g
    refine ⟨?_, ?_, ?_⟩
    · intro hcomm
      ext m
      change g (D₁ (g.symm (g (D₂ (g.symm m))))) = g (D₂ (g.symm (g (D₁ (g.symm m)))))
      rw [g.symm_apply_apply, g.symm_apply_apply]
      have hm : D₁ (D₂ (g.symm m)) = D₂ (D₁ (g.symm m)) :=
        congrArg (fun f : M →ₗ[R] M ↦ f (g.symm m)) hcomm
      rw [hm]
    · intro m
      exact Prod.ext (by simp) (by simp)
    · intro a b
      simp [map_sub]

import OMAStatements.S_mo_334056
import Mathlib

open OMA.S_mo_334056
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_334056.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E _ _ _ V
    exact ⟨Submodule.finrank_add_finrank_orthogonal V, Submodule.orthogonal_orthogonal V⟩
  · intro E _ _ _ TyY Tlim
    constructor
    · intro h
      have h2 := Submodule.orthogonal_le h
      rwa [Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal] at h2
    · exact Submodule.orthogonal_le
  · intro E₁ E₂ _ _ _ _ ξ
    refine ⟨?_, ?_⟩
    · rw [conormal, Submodule.top_orthogonal_eq_bot]
      exact bot_le
    · rw [conormal, Submodule.mem_orthogonal]
      constructor
      · intro h
        have h1 := h ((WithLp.linearEquiv 2 ℝ (E₁ × E₂)).symm ((WithLp.ofLp ξ).1, 0))
          ⟨(WithLp.ofLp ξ).1, trivial, rfl⟩
        rw [WithLp.prod_inner_apply] at h1
        have h2 : ⟪(WithLp.ofLp ξ).1, (WithLp.ofLp ξ).1⟫ = 0 := by
          simpa using h1
        exact inner_self_eq_zero.mp h2
      · intro h1 u hu
        obtain ⟨x, _, rfl⟩ := hu
        rw [WithLp.prod_inner_apply]
        simp [show ξ.fst = 0 from h1]
  · intro E _ _ _ V grad
    rw [conormal, Submodule.mem_orthogonal]
    constructor
    · intro h v hv; rw [real_inner_comm]; exact h v hv
    · intro h v hv; rw [real_inner_comm]; exact h v hv

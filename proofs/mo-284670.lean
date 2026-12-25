import OMAStatements.S_mo_284670
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_284670.main := by
  intro V _ _ S
  have hadd : ∀ φ ψ : V →L[ℝ] ℝ, φ ∈ OMA.S_mo_284670.dualCone S → ψ ∈ OMA.S_mo_284670.dualCone S →
      φ + ψ ∈ OMA.S_mo_284670.dualCone S := fun φ ψ hφ hψ v hv ↦ by
    change 0 ≤ φ v + ψ v; linarith [hφ v hv, hψ v hv]
  have hsmul : ∀ (c : ℝ) (φ : V →L[ℝ] ℝ), 0 ≤ c → φ ∈ OMA.S_mo_284670.dualCone S →
      c • φ ∈ OMA.S_mo_284670.dualCone S := fun c φ hc hφ v hv ↦ by
    change 0 ≤ c * φ v; exact mul_nonneg hc (hφ v hv)
  refine ⟨fun _ _ ↦ le_rfl, hadd, hsmul, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ hφ ψ hψ a b ha hb _
    exact hadd (a • φ) (b • ψ) (hsmul a φ ha hφ) (hsmul b ψ hb hψ)
  · have heq : OMA.S_mo_284670.dualCone S = ⋂ v ∈ S, {φ : V →L[ℝ] ℝ | 0 ≤ φ v} := by
      ext φ; simp [OMA.S_mo_284670.dualCone]
    rw [heq]
    refine isClosed_biInter fun v _ ↦ ?_
    exact isClosed_le continuous_const (ContinuousLinearMap.apply ℝ ℝ v).continuous
  · intro S₁ S₂ hsub φ hφ v hv
    exact hφ v (hsub hv)
  · apply Set.Subset.antisymm
    · intro φ hφ v hv
      have hcl : IsClosed {x : V | 0 ≤ φ x} := isClosed_le continuous_const φ.continuous
      have hsub : S ⊆ {x : V | 0 ≤ φ x} := hφ
      exact closure_minimal hsub hcl hv
    · intro φ hφ v hv
      exact hφ v (subset_closure hv)
  · intro φ ψ hφ hψ v hv
    change 0 < φ v + ψ v; linarith [hφ v hv, hψ v hv]

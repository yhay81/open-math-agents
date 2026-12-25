import OMAStatements.S_mo_325683
import Mathlib

open OMA.S_mo_325683

theorem OMA.solution : type_of% @OMA.S_mo_325683.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ Γ K x γ hγ k hk
    apply Quotient.sound
    exact ⟨γ⁻¹, Γ.inv_mem hγ, k⁻¹, K.inv_mem hk, by group⟩
  · intro G A _ _ Γ s f₁ f₂
    refine ⟨fun hinv γ hγ x => ?_, ?_, ?_⟩
    · unfold heckeOp
      apply Finset.sum_congr rfl; intro g _
      rw [mul_assoc, hinv γ hγ (x * g)]
    · funext x
      simp [heckeOp, Finset.sum_add_distrib]
    · funext x
      simp [heckeOp]
  · intro G A _ _ s t f hcomm
    funext x
    unfold heckeOp
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro h hh
    apply Finset.sum_congr rfl; intro g hg
    rw [mul_assoc, mul_assoc, hcomm g hg h hh]
  · intro n μ hμ
    have hsum : ∑ i : Fin n, μ i + ∑ i : Fin n, (1 - μ i) = n := by
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ i : Fin n, μ i + (1 - μ i) = 1 := fun i => by
        have := hμ i; omega
      simp [h1]
    exact ⟨by omega, fun i => by omega, hsum⟩

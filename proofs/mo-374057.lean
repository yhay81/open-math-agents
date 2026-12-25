import OMAStatements.S_mo_374057
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_374057.main := by
  have h12 : OMA.S_mo_374057.inAnnulus (1 / 2 : ℂ) (3 / 2 : ℂ) := by
    unfold OMA.S_mo_374057.inAnnulus
    norm_num
  have hgen : ∀ z₁ z₂ : ℂ, OMA.S_mo_374057.inAnnulus z₁ z₂ →
      z₁ ≠ 0 ∧ z₂ ≠ 0 ∧ z₁ ≠ 1 ∧ z₂ ≠ 1 ∧ z₁ ≠ z₂ ∧ ‖z₁ / z₂‖ < 1 ∧
        HasSum (fun n : ℕ ↦ (z₁ / z₂) ^ n) (z₂ / (z₂ - z₁)) := by
    intro z₁ z₂ ⟨hz1pos, hz1lt, hz2gt⟩
    have hz1ne : z₁ ≠ 0 := norm_pos_iff.mp hz1pos
    have hz2pos : 0 < ‖z₂‖ := by linarith
    have hz2ne : z₂ ≠ 0 := norm_pos_iff.mp hz2pos
    have hz1ne1 : z₁ ≠ 1 := fun h ↦ by rw [h, norm_one] at hz1lt; linarith
    have hz2ne1 : z₂ ≠ 1 := fun h ↦ by rw [h, norm_one] at hz2gt; linarith
    have hneq : z₁ ≠ z₂ := fun h ↦ by rw [h] at hz1lt; linarith
    have hnorm : ‖z₁ / z₂‖ < 1 := by
      rw [norm_div, div_lt_one hz2pos]; linarith
    have hsum : HasSum (fun n : ℕ ↦ (z₁ / z₂) ^ n) (z₂ / (z₂ - z₁)) := by
      have hg := hasSum_geometric_of_norm_lt_one hnorm
      have hsub : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hneq.symm
      have heq : (1 - z₁ / z₂)⁻¹ = z₂ / (z₂ - z₁) := by
        field_simp [hz2ne, hsub]
      rwa [heq] at hg
    exact ⟨hz1ne, hz2ne, hz1ne1, hz2ne1, hneq, hnorm, hsum⟩
  refine ⟨h12, hgen, ?_, ?_⟩
  · have h := (hgen (1 / 2) (3 / 2) h12).2.2.2.2.2.2
    norm_num at h
    exact h
  · intro z
    constructor
    · rintro ⟨hzpos, hzlt⟩
      rw [norm_inv, one_lt_inv₀ hzpos]; exact hzlt
    · intro hinv
      rw [norm_inv] at hinv
      have hzpos : 0 < ‖z‖ := by
        by_contra hle
        have h0 : ‖z‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg z)
        rw [h0, inv_zero] at hinv; linarith
      exact ⟨hzpos, (one_lt_inv₀ hzpos).mp hinv⟩

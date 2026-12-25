import OMAStatements.S_mo_319590
import Mathlib

open OMA.S_mo_319590 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_319590.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k F E _ _ _ _ _ _ _
    have hadd := trdeg_add_eq k F (A := E)
    refine ⟨?_, fun halg => ?_⟩
    · rw [← hadd]
      exact le_self_add
    · have h0 : Algebra.trdeg F E = 0 := by
        haveI := halg
        exact trdeg_eq_zero (R := F) (A := E)
      rw [← hadd, h0, add_zero]
  · intro C _ Alg X Y₁ Y₂ f₁ f₂ hY₁ hY₂ hu₁ hu₂
    obtain ⟨h12, hh12, _⟩ := hu₁ Y₂ hY₂ f₂
    obtain ⟨h21, hh21, _⟩ := hu₂ Y₁ hY₁ f₁
    have hid1 : h12 ≫ h21 = 𝟙 Y₁ := by
      obtain ⟨_, _, huniq⟩ := hu₁ Y₁ hY₁ f₁
      have hcomp : f₁ ≫ (h12 ≫ h21) = f₁ := by rw [← Category.assoc, hh12, hh21]
      exact (huniq (h12 ≫ h21) hcomp).trans (huniq (𝟙 Y₁) (Category.comp_id f₁)).symm
    have hid2 : h21 ≫ h12 = 𝟙 Y₂ := by
      obtain ⟨_, _, huniq⟩ := hu₂ Y₂ hY₂ f₂
      have hcomp : f₂ ≫ (h21 ≫ h12) = f₂ := by rw [← Category.assoc, hh21, hh12]
      exact (huniq (h21 ≫ h12) hcomp).trans (huniq (𝟙 Y₂) (Category.comp_id f₂)).symm
    exact ⟨⟨h12, h21, hid1, hid2⟩, hh12, hh21⟩
  · intro dimX dimY dimF aX hdim ha
    omega

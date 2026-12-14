import OMAStatements.S_mo_227610
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Pi

open OMA.S_mo_227610

theorem OMA.solution : type_of% @OMA.S_mo_227610.main := by
  intro n
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro f
      exact ⟨1, fun _ => rfl⟩
    · rintro f₁ f₂ ⟨π, hπ⟩
      refine ⟨π.symm, fun x => ?_⟩
      have h := hπ (x ∘ π.symm)
      have hcomp : (x ∘ π.symm) ∘ π = x := by
        funext i
        simp
      rw [hcomp] at h
      exact h.symm
    · rintro f₁ f₂ f₃ ⟨π₁, h₁⟩ ⟨π₂, h₂⟩
      refine ⟨π₁ * π₂, fun x => ?_⟩
      rw [h₁ x, h₂ (x ∘ π₁)]
      rfl
  · rintro f₁ f₂ ⟨π, hπ⟩
    refine Finset.card_bij (fun x _ => x ∘ π) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [← hπ x]
      exact hx
    · intro x _ y _ hxy
      funext i
      have h := congrFun hxy (π.symm i)
      simpa using h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨y ∘ π.symm, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hπ (y ∘ π.symm)]
        have hcomp : (y ∘ π.symm) ∘ π = y := by
          funext i
          simp
        rw [hcomp]
        exact hy
      · funext i
        simp

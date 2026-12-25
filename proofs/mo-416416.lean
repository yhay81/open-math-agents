import OMAStatements.S_mo_416416
import Mathlib

open OMA.S_mo_416416

theorem OMA.solution : type_of% @OMA.S_mo_416416.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n C D _ htr f
    let g : ∀ k, trunc n C k → D k := fun k y =>
      if h : k ≤ n then f k (cast (by simp [trunc, h]) y) else 0
    refine ⟨g, ?_, ?_⟩
    · intro k x
      by_cases h : k ≤ n
      · simp [g, truncProj, h]
      · exact Subsingleton.elim (α := D k) (h := htr k (by omega)) _ _
    · intro g' hg'
      funext k y
      by_cases h : k ≤ n
      · have hproj : truncProj n C k (cast (by simp [trunc, h]) y) = y := by
          simp [truncProj, h]
        have := hg' k (cast (by simp [trunc, h]) y)
        rw [hproj] at this
        simpa [g, h] using this
      · exact Subsingleton.elim (α := D k) (h := htr k (by omega)) _ _
  · intro A _ m₁ m₂
    exact Subsingleton.elim m₁ m₂
  · intro A _ η h2 htf
    ext a
    have ha : η a + η a = 0 := congrArg (fun φ : A →+ A => φ a) h2
    rw [← two_nsmul] at ha
    exact htf (η a) ha
  · intro A B _ _ ηA ηB f hA hB htf a
    have hf1 : f (ηA a) + f (ηA a) = 0 := by
      rw [← map_add]
      have ha : ηA a + ηA a = 0 := congrArg (fun φ : A →+ A => φ a) hA
      rw [ha, map_zero]
    have hf2 : ηB (f a) + ηB (f a) = 0 := congrArg (fun φ : B →+ B => φ (f a)) hB
    rw [← two_nsmul] at hf1 hf2
    rw [htf _ hf1, htf _ hf2]

import OMAStatements.S_mo_395825
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_395825.main := by
  constructor
  · intro n α β c
    refine ⟨?_, ?_, ?_⟩
    · intro hb
      simp [Finset.sum_add_distrib, hb]
    · intro hb
      simp [Finset.sum_neg_distrib, hb]
    · intro hnr
      refine ⟨?_, ?_, ?_⟩
      · intro i j ⟨k, hk⟩
        exact hnr i j ⟨k, by linarith⟩
      · intro i j ⟨k, hk⟩
        exact hnr i j ⟨-k, by push_cast; linarith⟩
      · intro i j heq
        exact hnr i j ⟨0, by simp [heq]⟩
  · intro F _ _ _ χ ⟨g, hg⟩
    have hsum : ∑ x : Fˣ, (χ x : ℂ) = 0 := by
      have hshift : (χ g : ℂ) * ∑ x : Fˣ, (χ x : ℂ) = ∑ x : Fˣ, (χ x : ℂ) := by
        rw [Finset.mul_sum]
        calc ∑ x : Fˣ, (χ g : ℂ) * (χ x : ℂ)
            = ∑ x : Fˣ, (χ (g * x) : ℂ) := by
              congr 1; ext x; rw [map_mul]; rfl
          _ = ∑ x : Fˣ, (χ x : ℂ) :=
              Equiv.sum_comp (Equiv.mulLeft g) (fun x : Fˣ ↦ (χ x : ℂ))
      have hsub : ((χ g : ℂ) - 1) * ∑ x : Fˣ, (χ x : ℂ) = 0 := by linear_combination hshift
      have hne : (χ g : ℂ) - 1 ≠ 0 := by
        intro h0
        apply hg
        exact Units.ext (sub_eq_zero.mp h0)
      exact (mul_eq_zero.mp hsub).resolve_left hne
    have hsq : ((χ (-1) : ℂ)) ^ 2 = 1 := by
      have h1 : χ (-1) * χ (-1) = 1 := by
        rw [← map_mul, neg_one_mul, neg_neg, map_one]
      have hv := congrArg Units.val h1
      simpa [sq] using hv
    have hfac : ((χ (-1) : ℂ) - 1) * ((χ (-1) : ℂ) + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact ⟨hsum, Or.inl (sub_eq_zero.mp h1)⟩
    · exact ⟨hsum, Or.inr (eq_neg_of_add_eq_zero_left h2)⟩

import OMAStatements.S_mo_433491
import Mathlib.Analysis.InnerProductSpace.PiL2

open OMA.S_mo_433491

private lemma polar_anti {n : ℕ} {Λ₁ Λ₂ : AddSubgroup (EuclideanSpace ℝ (Fin n))}
    (h : Λ₁ ≤ Λ₂) : polar Λ₂ ≤ polar Λ₁ :=
  fun _ hx y hy => hx y (h hy)

private lemma le_polar_polar {n : ℕ} (Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))) :
    Λ ≤ polar (polar Λ) := by
  intro y hy x hx
  obtain ⟨k, hk⟩ := hx y hy
  exact ⟨k, by rw [real_inner_comm, hk]⟩

theorem OMA.solution : type_of% @OMA.S_mo_433491.main := by
  intro n
  refine ⟨fun _ _ h => polar_anti h, le_polar_polar, fun Λ => ?_, ?_⟩
  · exact le_antisymm (polar_anti (le_polar_polar Λ)) (le_polar_polar (polar Λ))
  · apply le_antisymm
    · intro x hx i
      have hei : EuclideanSpace.single i (1 : ℝ) ∈ intLattice n := by
        intro j
        by_cases h : j = i
        · subst h; exact ⟨1, by simp⟩
        · exact ⟨0, by simp [EuclideanSpace.single_apply, h]⟩
      obtain ⟨k, hk⟩ := hx _ hei
      refine ⟨k, ?_⟩
      simpa [EuclideanSpace.inner_single_right] using hk
    · intro x hx y hy
      choose a ha using hx
      choose b hb using hy
      refine ⟨∑ i : Fin n, a i * b i, ?_⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [ha i, hb i, mul_comm]

import OMAStatements.S_mo_434759
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_434759.main := by
  constructor
  · intro X _ U hopen hmono hcov
    have hcomp : ∀ K : Set X, IsCompact K → ∃ N : ℕ, K ⊆ U N := by
      intro K hK
      have hsub : K ⊆ ⋃ n : ℕ, U n := by rw [hcov]; exact Set.subset_univ K
      obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hopen hsub
      refine ⟨s.sup id, fun x hx => ?_⟩
      have hx' := hs hx
      simp only [Set.mem_iUnion] at hx'
      obtain ⟨n, hn, hxn⟩ := hx'
      exact hmono (Finset.le_sup (f := id) hn) hxn
    refine ⟨hcomp, ?_, ?_⟩
    · intro C _ _ γ
      obtain ⟨N, hN⟩ := hcomp (Set.range γ) (isCompact_range γ.continuous)
      exact ⟨N, fun c => hN ⟨c, rfl⟩⟩
    · intro hpc x y
      have hx : x ∈ ⋃ n : ℕ, U n := by rw [hcov]; trivial
      have hy : y ∈ ⋃ n : ℕ, U n := by rw [hcov]; trivial
      simp only [Set.mem_iUnion] at hx hy
      obtain ⟨m, hm⟩ := hx
      obtain ⟨n, hn⟩ := hy
      have hx' : x ∈ U (max m n) := hmono (le_max_left m n) hm
      have hy' : y ∈ U (max m n) := hmono (le_max_right m n) hn
      obtain ⟨γ, _⟩ := hpc (max m n) x hx' y hy'
      exact ⟨γ⟩
  · intro f hunb ⟨B, hB⟩
    obtain ⟨n, hn⟩ := hunb B
    exact not_le_of_gt hn (hB n)

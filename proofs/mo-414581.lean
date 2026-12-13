import OMAStatements.S_mo_414581
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma

open OMA.S_mo_414581

theorem OMA.solution : type_of% @OMA.S_mo_414581.main := by
  intro D _ _ _
  apply ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hne
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ y₂ := fun h => hne (Prod.ext hx h)
    obtain ⟨g, hg1, hg2, -⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := y₁)) (isClosed_singleton (x := y₂))
      (Set.disjoint_singleton.mpr hy)
    let h : C(D × D, ℝ) :=
      ((ContinuousMap.const D (1 : ℝ)).comp ContinuousMap.fst) * (g.comp ContinuousMap.snd)
    refine ⟨h, ⟨h, Algebra.subset_adjoin ⟨ContinuousMap.const D 1, g, rfl⟩, rfl⟩, ?_⟩
    have h1 : g y₁ = 0 := hg1 (Set.mem_singleton y₁)
    have h2 : g y₂ = 1 := hg2 (Set.mem_singleton y₂)
    simp [h, h1, h2]
  · obtain ⟨f, hf1, hf2, -⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := x₁)) (isClosed_singleton (x := x₂))
      (Set.disjoint_singleton.mpr hx)
    let h : C(D × D, ℝ) :=
      (f.comp ContinuousMap.fst) * ((ContinuousMap.const D (1 : ℝ)).comp ContinuousMap.snd)
    refine ⟨h, ⟨h, Algebra.subset_adjoin ⟨f, ContinuousMap.const D 1, rfl⟩, rfl⟩, ?_⟩
    have h1 : f x₁ = 0 := hf1 (Set.mem_singleton x₁)
    have h2 : f x₂ = 1 := hf2 (Set.mem_singleton x₂)
    simp [h, h1, h2]

import OMAStatements.S_mo_444291
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_444291.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι X P h exc_x
    exact ⟨-2, fun i => h i exc_x⟩
  · intro ι X s P hmono hent x
    have hpt : ∀ i : ι, ∃ ρ : ℤ, i ∈ s → P i ρ x := by
      intro i
      by_cases hi : i ∈ s
      · obtain ⟨ρ, hρ⟩ := hent i hi x
        exact ⟨ρ, fun _ => hρ⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose f hf using hpt
    by_cases hs : s.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hs
      refine ⟨s.sup' ⟨i₀, hi₀⟩ f, fun i hi => ?_⟩
      exact hmono i (f i) (s.sup' ⟨i₀, hi₀⟩ f) x (Finset.le_sup' f hi) (hf i hi)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨0, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  · refine ⟨fun n => ⟨(n : ℤ), le_rfl⟩, fun ⟨ρ, hρ⟩ => ?_⟩
    have := hρ (Int.toNat (max ρ 0) + 1)
    omega

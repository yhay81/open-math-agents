import OMAStatements.S_mo_337266
import Mathlib.MeasureTheory.Measure.Dirac

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_337266.main := by
  intro X _ _ x μ ν _ _ t ht0 ht1 hcomb
  have hzero : t * μ {x}ᶜ + (1 - t) * ν {x}ᶜ = 0 := by
    have hev := congrArg (fun m : Measure X => m {x}ᶜ) hcomb
    simp [Measure.dirac_apply' x (measurableSet_singleton x).compl] at hev
    exact hev.symm
  have ht_ne : t ≠ 0 := ne_of_gt ht0
  have h1t_ne : (1 : ENNReal) - t ≠ 0 := tsub_pos_of_lt ht1 |>.ne'
  have hμ0 : μ {x}ᶜ = 0 := by
    have h1 : t * μ {x}ᶜ = 0 := (add_eq_zero.mp hzero).1
    exact (mul_eq_zero.mp h1).resolve_left ht_ne
  have hν0 : ν {x}ᶜ = 0 := by
    have h1 : (1 - t) * ν {x}ᶜ = 0 := (add_eq_zero.mp hzero).2
    exact (mul_eq_zero.mp h1).resolve_left h1t_ne
  have haux : ∀ (ρ : Measure X) [IsProbabilityMeasure ρ], ρ {x}ᶜ = 0 → ρ = Measure.dirac x := by
    intro ρ _ hρ0
    ext s hs
    rw [Measure.dirac_apply' x hs]
    by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs]
      have hsc : ρ sᶜ = 0 :=
        le_antisymm ((measure_mono (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hxs))).trans_eq hρ0)
          zero_le
      have huniv : ρ s + ρ sᶜ = 1 := by
        rw [measure_add_measure_compl hs, measure_univ]
      simpa [hsc] using huniv
    · rw [Set.indicator_of_notMem hxs]
      exact le_antisymm
        ((measure_mono (Set.subset_compl_singleton_iff.mpr hxs)).trans_eq hρ0)
        zero_le
  exact ⟨haux μ hμ0, haux ν hν0⟩

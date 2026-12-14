import OMAStatements.S_mo_342969

theorem OMA.solution : type_of% @OMA.S_mo_342969.main := by
  intro X _ w θ hw
  dsimp only
  have hA : ∀ (A : Set X), MeasurableSet A →
      MeasureTheory.Measure.sum (fun j => w j • MeasureTheory.Measure.dirac (θ j)) A =
      ∑' j, w j * A.indicator (1 : X → ENNReal) (θ j) := by
    intro A hAm
    rw [MeasureTheory.Measure.sum_apply _ hAm]
    congr 1
    funext j
    rw [MeasureTheory.Measure.smul_apply, smul_eq_mul, MeasureTheory.Measure.dirac_apply' _ hAm]
  refine ⟨⟨?_⟩, hA⟩
  rw [hA Set.univ MeasurableSet.univ]
  simpa using hw

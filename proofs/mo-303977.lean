import OMAStatements.S_mo_303977
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open OMA.S_mo_303977 MeasureTheory

private lemma measurable_cost {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] :
    Measurable (fun p : X × X => ENNReal.ofReal (dist p.1 p.2 ^ 2)) := by
  have hcont : Continuous (fun p : X × X => ENNReal.ofReal (dist p.1 p.2 ^ 2)) :=
    ENNReal.continuous_ofReal.comp ((continuous_dist.pow 2))
  exact hcont.measurable

theorem OMA.solution : type_of% @OMA.S_mo_303977.main := by
  intro X _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro μ ν
    unfold wasserstein2
    congr 1
    apply congrArg sInf
    ext c
    constructor <;> rintro ⟨π, h1, h2, rfl⟩
    · refine ⟨π.map Prod.swap, ?_, ?_, ?_⟩
      · rw [Measure.map_map measurable_fst measurable_swap]; exact h2
      · rw [Measure.map_map measurable_snd measurable_swap]; exact h1
      · rw [lintegral_map measurable_cost measurable_swap]
        refine lintegral_congr fun p => ?_
        simp [dist_comm]
    · refine ⟨π.map Prod.swap, ?_, ?_, ?_⟩
      · rw [Measure.map_map measurable_fst measurable_swap]; exact h2
      · rw [Measure.map_map measurable_snd measurable_swap]; exact h1
      · rw [lintegral_map measurable_cost measurable_swap]
        refine lintegral_congr fun p => ?_
        simp [dist_comm]
  · intro μ
    unfold wasserstein2
    have hdiag : Measurable (fun x : X => (x, x)) := measurable_id.prodMk measurable_id
    have h0 : (0 : ENNReal) ∈ {c : ENNReal | ∃ π : Measure (X × X),
        π.map Prod.fst = μ ∧ π.map Prod.snd = μ ∧
        c = ∫⁻ p : X × X, ENNReal.ofReal (dist p.1 p.2 ^ 2) ∂π} := by
      refine ⟨μ.map (fun x => (x, x)), ?_, ?_, ?_⟩
      · rw [Measure.map_map measurable_fst hdiag]; exact Measure.map_id
      · rw [Measure.map_map measurable_snd hdiag]; exact Measure.map_id
      · rw [lintegral_map measurable_cost hdiag]
        simp
    have hle : sInf {c : ENNReal | ∃ π : Measure (X × X),
        π.map Prod.fst = μ ∧ π.map Prod.snd = μ ∧
        c = ∫⁻ p : X × X, ENNReal.ofReal (dist p.1 p.2 ^ 2) ∂π} ≤ 0 := sInf_le h0
    rw [le_zero_iff.1 hle]
    norm_num
  · intro x y
    unfold wasserstein2
    have hsInf : sInf {c : ENNReal | ∃ π : Measure (X × X),
        π.map Prod.fst = Measure.dirac x ∧ π.map Prod.snd = Measure.dirac y ∧
        c = ∫⁻ p : X × X, ENNReal.ofReal (dist p.1 p.2 ^ 2) ∂π} =
        ENNReal.ofReal (dist x y ^ 2) := by
      apply le_antisymm
      · apply sInf_le
        refine ⟨Measure.dirac (x, y), ?_, ?_, ?_⟩
        · exact Measure.map_dirac' measurable_fst (x, y)
        · exact Measure.map_dirac' measurable_snd (x, y)
        · rw [lintegral_dirac]
      · apply le_sInf
        rintro c ⟨π, h1, h2, rfl⟩
        have hfst0 : π (Prod.fst ⁻¹' ({x}ᶜ : Set X)) = 0 := by
          have hm : MeasurableSet ({x}ᶜ : Set X) := (measurableSet_singleton x).compl
          rw [← Measure.map_apply measurable_fst hm, h1, Measure.dirac_apply' x hm]
          simp
        have hsnd0 : π (Prod.snd ⁻¹' ({y}ᶜ : Set X)) = 0 := by
          have hm : MeasurableSet ({y}ᶜ : Set X) := (measurableSet_singleton y).compl
          rw [← Measure.map_apply measurable_snd hm, h2, Measure.dirac_apply' y hm]
          simp
        have hcompl0 : π ({(x, y)}ᶜ : Set (X × X)) = 0 := by
          have hsub : ({(x, y)}ᶜ : Set (X × X)) ⊆
              (Prod.fst ⁻¹' ({x}ᶜ : Set X)) ∪ (Prod.snd ⁻¹' ({y}ᶜ : Set X)) := by
            intro p hp
            by_contra h
            simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff,
              Set.mem_singleton_iff, not_or, not_not] at h
            exact hp (Prod.ext h.1 h.2)
          have hle := (measure_mono (μ := π) hsub).trans (measure_union_le _ _)
          rw [hfst0, hsnd0, add_zero] at hle
          exact le_zero_iff.1 hle
        have huniv : π Set.univ = 1 := by
          have := Measure.map_apply measurable_fst MeasurableSet.univ (μ := π)
          rw [h1, Set.preimage_univ] at this
          simpa using this.symm
        have hpt : π {(x, y)} = 1 := by
          have hadd := measure_add_measure_compl (μ := π) (measurableSet_singleton (x, y))
          rw [hcompl0, add_zero, huniv] at hadd
          exact hadd
        calc
          ENNReal.ofReal (dist x y ^ 2)
            = ENNReal.ofReal (dist x y ^ 2) * π {(x, y)} := by rw [hpt, mul_one]
          _ = ∫⁻ _ in ({(x, y)} : Set (X × X)), ENNReal.ofReal (dist x y ^ 2) ∂π := by
              rw [setLIntegral_const]
          _ = ∫⁻ p in ({(x, y)} : Set (X × X)), ENNReal.ofReal (dist p.1 p.2 ^ 2) ∂π := by
              refine setLIntegral_congr_fun (measurableSet_singleton (x, y)) ?_
              intro p hp
              rw [Set.mem_singleton_iff.1 hp]
          _ ≤ ∫⁻ p : X × X, ENNReal.ofReal (dist p.1 p.2 ^ 2) ∂π :=
              setLIntegral_le_lintegral _ _
    rw [hsInf, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg (dist x y)) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    rw [← Real.rpow_natCast (dist x y) 2, ← Real.rpow_mul dist_nonneg]
    norm_num

import OMAStatements.S_mo_422596

open Filter MeasureTheory OMA.S_mo_422596

theorem OMA.solution : type_of% @OMA.S_mo_422596.main := by
  let : TopologicalSpace (Fin 2) := ⊥
  let : DiscreteTopology (Fin 2) := ⟨rfl⟩
  let : MeasurableSpace (ℤ → Fin 2) := borel (ℤ → Fin 2)
  have : BorelSpace (ℤ → Fin 2) := ⟨rfl⟩
  let x₀ : ℤ → Fin 2 := fun _ => 0
  have hshift_x₀ : shift x₀ = x₀ := rfl
  have hshift_iter : ∀ n : ℕ, shift^[n] x₀ = x₀ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hshift_x₀]
  have hshift_cont : Continuous shift := by
    refine continuous_pi fun k => ?_
    exact continuous_apply (k + 1)
  have hshift_meas : Measurable shift := hshift_cont.measurable
  refine ⟨{x₀}, ?_, ?_, ?_, ?_⟩
  · refine ⟨Set.singleton_nonempty x₀, isClosed_singleton, ?_⟩
    ext y
    simp [hshift_x₀]
  · intro Y hYX hYne _ _
    obtain ⟨y, hy⟩ := hYne
    have hyx : y = x₀ := hYX hy
    ext z
    constructor
    · exact fun hz => hYX hz
    · intro hz
      have hzx : z = x₀ := hz
      rw [hzx, ← hyx]
      exact hy
  · have hcomp : ∀ n : ℕ, wordComplexity {x₀} n = 1 := by
      intro n
      unfold wordComplexity
      have hset : (Set.toFinite (words {x₀} n)).toFinset = {fun _ : Fin n => (0 : Fin 2)} := by
        ext w
        simp only [Set.Finite.mem_toFinset, Finset.mem_singleton, words, Set.mem_ofPred_eq,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, rfl, hx⟩
          funext i
          exact (hx i).symm
        · rintro rfl
          exact ⟨x₀, rfl, fun _ => rfl⟩
      rw [hset, Finset.card_singleton]
    have hfun : (fun n : ℕ => Real.log (wordComplexity {x₀} n : ℝ) / (n : ℝ)) = fun _ => 0 := by
      funext n
      rw [hcomp n]
      simp
    rw [hfun]
    exact tendsto_const_nhds
  · refine ⟨Measure.dirac x₀, inferInstance, ?_, ?_, ?_⟩
    · rw [Measure.dirac_apply' _ (isClosed_singleton.measurableSet.compl)]
      simp
    · refine ⟨hshift_meas, ?_⟩
      rw [Measure.map_dirac x₀, hshift_x₀]
    · intro A B hA hB
      have hconst : ∀ n : ℕ,
          Measure.dirac x₀ (A ∩ shift^[n] ⁻¹' B) = Measure.dirac x₀ A * Measure.dirac x₀ B := by
        intro n
        have hBn : MeasurableSet (shift^[n] ⁻¹' B) := (hshift_meas.iterate n) hB
        rw [Measure.dirac_apply' _ (hA.inter hBn), Measure.dirac_apply' _ hA,
          Measure.dirac_apply' _ hB]
        by_cases hxA : x₀ ∈ A <;> by_cases hxB : x₀ ∈ B <;>
          simp [Set.indicator, hxA, hxB, hshift_iter n]
      simp_rw [hconst]
      exact tendsto_const_nhds

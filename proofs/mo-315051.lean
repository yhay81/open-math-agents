import OMAStatements.S_mo_315051
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_315051.main := by
  intro K hc hn s hs
  letI : MeasurableSpace ℝ := MeasurableSpace.generateFrom OMA.S_mo_315051.jordan
  have hsub : s = ⋃ (i : ℕ) (m : ℕ), s ∩ K i ∩ Set.Icc (-(m : ℝ)) (m : ℝ) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs hx)
      obtain ⟨m, hm⟩ := exists_nat_ge |x|
      refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨m, ⟨hx, hi⟩, ?_⟩⟩
      exact abs_le.mp hm
    · intro hx
      obtain ⟨_, _, ⟨hxs, _⟩, _⟩ := Set.mem_iUnion.mp hx |>.imp fun _ h => Set.mem_iUnion.mp h
      exact hxs
  rw [hsub]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun m => ?_
  refine MeasurableSpace.measurableSet_generateFrom ⟨?_, ?_⟩
  · exact (Metric.isBounded_Icc (-(m : ℝ)) (m : ℝ)).subset fun _ hx => hx.2
  · have hcl : IsClosed (K i) := hc i
    have hfront : frontier (s ∩ K i ∩ Set.Icc (-(m : ℝ)) (m : ℝ)) ⊆ K i := by
      intro x hx
      have h1 : x ∈ closure (s ∩ K i ∩ Set.Icc (-(m : ℝ)) (m : ℝ)) := hx.1
      exact hcl.closure_subset_iff.mpr (fun _ hy => hy.1.2) h1
    exact MeasureTheory.measure_mono_null hfront (hn i)

import OMAStatements.S_mo_105943

-- Problem: Bounded variation functions on [a, b] form a unital ℝ-algebra (MathOverflow 105943)
-- Upstream: statements/mo-105943.lean (declaration OMA.S_mo_105943.main)
-- Credit: @yhay81

open OMA.S_mo_105943 in
theorem OMA.solution : type_of% @OMA.S_mo_105943.main := by
  intro a b f g c
  have hconst : BoundedVariationOn (fun _ : ℝ => c) (Set.Icc a b) := by
    refine ne_of_lt (lt_of_le_of_lt (iSup_le ?_) ENNReal.zero_lt_top)
    rintro ⟨n, ⟨u, _, _⟩⟩
    simp
  refine ⟨hconst, fun hf hg => ⟨?_, ?_, hf.mul hg⟩⟩
  · have hadd : eVariationOn (f + g) (Set.Icc a b) ≤
        eVariationOn f (Set.Icc a b) + eVariationOn g (Set.Icc a b) := by
      refine iSup_le ?_
      rintro ⟨n, ⟨u, u_mono, u_mem⟩⟩
      calc ∑ i ∈ Finset.range n, edist ((f + g) (u (i + 1))) ((f + g) (u i))
          ≤ ∑ i ∈ Finset.range n,
              (edist (f (u (i + 1))) (f (u i)) + edist (g (u (i + 1))) (g (u i))) := by
            gcongr with i _
            simp only [Pi.add_apply, edist_eq_enorm_sub]
            rw [show f (u (i + 1)) + g (u (i + 1)) - (f (u i) + g (u i)) =
              (f (u (i + 1)) - f (u i)) + (g (u (i + 1)) - g (u i)) by ring]
            exact enorm_add_le _ _
        _ = ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) +
            ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) := Finset.sum_add_distrib
        _ ≤ eVariationOn f (Set.Icc a b) + eVariationOn g (Set.Icc a b) := by
            gcongr
            · exact eVariationOn.sum_le_of_monotoneOn_Iic (u_mono.monotoneOn _) (fun i _ => u_mem i)
            · exact eVariationOn.sum_le_of_monotoneOn_Iic (u_mono.monotoneOn _) (fun i _ => u_mem i)
    exact ne_of_lt (lt_of_le_of_lt hadd (ENNReal.add_lt_top.2 ⟨hf.lt_top, hg.lt_top⟩))
  · exact hconst.mul hf

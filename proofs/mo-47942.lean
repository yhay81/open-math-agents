import OMAStatements.S_mo_47942
import Mathlib

open OMA.S_mo_47942

theorem OMA.solution : type_of% @OMA.S_mo_47942.main := by
  constructor
  · -- (1) Compactness + local positivity / MVT
    intro G _ _ δ K K' hδ hKc hK'c hderiv hnn hposZ
    have hlocal : ∀ P : G, ∃ (ε : ℝ) (U : Set G),
        0 < ε ∧ ε ≤ δ ∧ IsOpen U ∧ P ∈ U ∧
        ∀ t ∈ Set.Ioo 0 ε, ∀ Q ∈ U, 0 < K t Q := by
      intro P
      rcases eq_or_lt_of_le (hnn P) with h0 | hpos
      · have hK'pos : 0 < K' 0 P := hposZ P h0.symm
        have hmem : (0, P) ∈ Set.Icc 0 δ ×ˢ (Set.univ : Set G) :=
          ⟨⟨le_rfl, le_of_lt hδ⟩, Set.mem_univ P⟩
        have hnhds : { p : ℝ × G | 0 < K' p.1 p.2 } ∈
            nhdsWithin (0, P) (Set.Icc 0 δ ×ˢ Set.univ) :=
          (hK'c.continuousWithinAt hmem).eventually (Ioi_mem_nhds hK'pos)
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hnhds
        obtain ⟨W, hWnhds, hWsub⟩ := hnhds
        rw [nhds_prod_eq, Filter.mem_prod_iff] at hWnhds
        obtain ⟨S, hSnhds, U, hUnhds, hSU⟩ := hWnhds
        obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.mp hSnhds
        obtain ⟨V, hVU, hVopen, hPV⟩ := mem_nhds_iff.mp hUnhds
        refine ⟨min δ r, V, lt_min hδ hr, min_le_left _ _, hVopen, hPV, ?_⟩
        intro t ⟨ht0, htε⟩ Q hQV
        have htδ : t ≤ δ := le_of_lt (lt_of_lt_of_le htε (min_le_left _ _))
        have hstrict : StrictMonoOn (fun s => K s Q) (Set.Icc 0 t) := by
          refine strictMonoOn_of_deriv_pos (convex_Icc 0 t) ?_ ?_
          · exact fun s hs => (hderiv s ⟨hs.1, hs.2.trans htδ⟩ Q).continuousAt.continuousWithinAt
          · intro s hs
            rw [interior_Icc] at hs
            rw [(hderiv s ⟨le_of_lt hs.1, le_of_lt (lt_of_lt_of_le hs.2 htδ)⟩ Q).deriv]
            have hsr : s ∈ Metric.ball (0 : ℝ) r := by
              rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
              exact lt_trans hs.2 (lt_of_lt_of_le htε (min_le_right _ _))
            have hpair : (s, Q) ∈ W ∩ (Set.Icc 0 δ ×ˢ Set.univ) :=
              ⟨hSU ⟨hrS hsr, hVU hQV⟩, ⟨⟨le_of_lt hs.1, le_of_lt (lt_of_lt_of_le hs.2 htδ)⟩, Set.mem_univ Q⟩⟩
            exact hWsub hpair
        have hlt := hstrict ⟨le_rfl, le_of_lt ht0⟩ ⟨le_of_lt ht0, le_rfl⟩ ht0
        linarith [hnn Q]
      · have hmem : (0, P) ∈ Set.Icc 0 δ ×ˢ (Set.univ : Set G) :=
          ⟨⟨le_rfl, le_of_lt hδ⟩, Set.mem_univ P⟩
        have hnhds : { p : ℝ × G | 0 < K p.1 p.2 } ∈
            nhdsWithin (0, P) (Set.Icc 0 δ ×ˢ Set.univ) :=
          (hKc.continuousWithinAt hmem).eventually (Ioi_mem_nhds hpos)
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hnhds
        obtain ⟨W, hWnhds, hWsub⟩ := hnhds
        rw [nhds_prod_eq, Filter.mem_prod_iff] at hWnhds
        obtain ⟨S, hSnhds, U, hUnhds, hSU⟩ := hWnhds
        obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.mp hSnhds
        obtain ⟨V, hVU, hVopen, hPV⟩ := mem_nhds_iff.mp hUnhds
        refine ⟨min δ r, V, lt_min hδ hr, min_le_left _ _, hVopen, hPV, ?_⟩
        intro t ⟨ht0, htε⟩ Q hQV
        have htr : t ∈ Metric.ball (0 : ℝ) r := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
          exact lt_of_lt_of_le htε (min_le_right _ _)
        have htδ : t ≤ δ := le_of_lt (lt_of_lt_of_le htε (min_le_left _ _))
        have hpair : (t, Q) ∈ W ∩ (Set.Icc 0 δ ×ˢ Set.univ) :=
          ⟨hSU ⟨hrS htr, hVU hQV⟩, ⟨⟨le_of_lt ht0, htδ⟩, Set.mem_univ Q⟩⟩
        exact hWsub hpair
    choose ε U hεpos hεle hUopen hPmem hUpos using hlocal
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUopen
      (fun P _ => Set.mem_iUnion.mpr ⟨P, hPmem P⟩)
    by_cases hne : s.Nonempty
    · let ε₀ := s.inf' hne ε
      have hε₀pos : 0 < ε₀ := (Finset.lt_inf'_iff hne).mpr fun P _ => hεpos P
      have hε₀le : ε₀ ≤ δ := by
        obtain ⟨P, hP⟩ := hne
        exact (Finset.inf'_le ε hP).trans (hεle P)
      refine ⟨ε₀, hε₀pos, hε₀le, fun t ⟨ht0, htε⟩ Q => ?_⟩
      have hmem := hs (Set.mem_univ Q)
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨P, hPs, hQU⟩ := hmem
      exact hUpos P t ⟨ht0, lt_of_lt_of_le htε (Finset.inf'_le ε hPs)⟩ Q hQU
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine ⟨δ, hδ, le_rfl, fun _ _ Q => ?_⟩
      have hmem := hs (Set.mem_univ Q)
      simp at hmem
  · -- (2) Sharpness on the zero set
    intro G δ K K' P₀ _ hderiv h0 hnonpos t ⟨ht0, htδ⟩
    have hanti : AntitoneOn (fun s => K s P₀) (Set.Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) ?_ ?_ ?_
      · exact fun s hs => (hderiv s ⟨hs.1, hs.2.trans (le_of_lt htδ)⟩).continuousAt.continuousWithinAt
      · exact fun s hs => (hderiv s ⟨(interior_subset hs).1, (interior_subset hs).2.trans (le_of_lt htδ)⟩).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hderiv s ⟨le_of_lt hs.1, le_of_lt (lt_trans hs.2 htδ)⟩).deriv]
        exact hnonpos s ⟨hs.1, lt_trans hs.2 htδ⟩
    have hle := hanti ⟨le_rfl, le_of_lt ht0⟩ ⟨le_of_lt ht0, le_rfl⟩ (le_of_lt ht0)
    linarith

import OMAStatements.S_mo_491313
import Mathlib

open OMA.S_mo_491313

theorem OMA.solution : type_of% @OMA.S_mo_491313.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M _ _ E _ _ _
    infer_instance
  · intro M _ _ E F _ _ _ _ T
    let L₀ : C(M, E) →ₗ[ℝ] C(M, F) :=
      { toFun := fun ξ =>
          ⟨fun x => T x (ξ x), isBoundedBilinearMap_apply.continuous.comp (T.continuous.prodMk ξ.continuous)⟩
        map_add' := fun ξ η => by ext x; exact map_add (T x) (ξ x) (η x)
        map_smul' := fun r ξ => by ext x; exact map_smul (T x) r (ξ x) }
    have hbound : ∀ ξ : C(M, E), ‖L₀ ξ‖ ≤ ‖T‖ * ‖ξ‖ := fun ξ => by
      rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg T) (norm_nonneg ξ))]
      intro x
      calc ‖T x (ξ x)‖ ≤ ‖T x‖ * ‖ξ x‖ := ContinuousLinearMap.le_opNorm (T x) (ξ x)
        _ ≤ ‖T‖ * ‖ξ‖ := mul_le_mul (ContinuousMap.norm_coe_le_norm T x)
            (ContinuousMap.norm_coe_le_norm ξ x) (norm_nonneg _) (norm_nonneg T)
    let L : C(M, E) →L[ℝ] C(M, F) := LinearMap.mkContinuous L₀ ‖T‖ hbound
    exact ⟨L, fun _ _ => rfl, LinearMap.mkContinuous_norm_le L₀ (norm_nonneg T) hbound⟩
  · intro M _ _ E F G _ _ _ _ _ _ T S L₁ L₂ L₁₂ Lid h1 h2 h12 hid
    constructor
    · ext ξ x
      change L₁₂ ξ x = L₂ (L₁ ξ) x
      rw [h12, h2, h1]
    · ext ξ x
      change Lid ξ x = ξ x
      exact hid ξ x
  · intro M _ _ E _ _ O hO
    rw [isOpen_iff_mem_nhds]
    intro ξ hξ
    have hstep : ∀ x : M, ∃ U ∈ nhds x, ∃ δ > 0, ∀ y ∈ U, ∀ v : E, ‖v - ξ y‖ < δ → (y, v) ∈ O := by
      intro x
      have hmem : O ∈ nhds (x, ξ x) := hO.mem_nhds (hξ x)
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
      obtain ⟨U₁, hU₁, V, hV, hUV⟩ := hmem
      rw [Metric.mem_nhds_iff] at hV
      obtain ⟨ε, hε, hball⟩ := hV
      have hcont : ∀ᶠ y in nhds x, ‖ξ y - ξ x‖ < ε / 2 := by
        have := ξ.continuous.continuousAt.tendsto.eventually (Metric.ball_mem_nhds (ξ x) (half_pos hε))
        filter_upwards [this] with y hy
        rw [← dist_eq_norm]; exact hy
      refine ⟨U₁ ∩ { y | ‖ξ y - ξ x‖ < ε / 2 }, Filter.inter_mem hU₁ hcont, ε / 2, half_pos hε, ?_⟩
      rintro y ⟨hy1, hy2⟩ v hv
      apply hUV
      refine ⟨hy1, hball ?_⟩
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖v - ξ x‖ = ‖(v - ξ y) + (ξ y - ξ x)‖ := by congr 1; abel
        _ ≤ ‖v - ξ y‖ + ‖ξ y - ξ x‖ := norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hv hy2
        _ = ε := add_halves ε
    choose U hU δ hδ hspec using hstep
    obtain ⟨s, _, hs⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ => hU x)
    by_cases hne : s.Nonempty
    · let δ₀ := s.inf' hne δ
      have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff hne).mpr (fun x _ => hδ x)
      refine Filter.mem_of_superset (Metric.ball_mem_nhds ξ hδ₀) ?_
      intro η hη y
      have hyU : y ∈ ⋃ x ∈ s, U x := hs (Set.mem_univ y)
      obtain ⟨x, hxs, hyx⟩ := Set.mem_iUnion₂.mp hyU
      apply hspec x y hyx (η y)
      calc ‖η y - ξ y‖ = ‖(η - ξ) y‖ := rfl
        _ ≤ ‖η - ξ‖ := ContinuousMap.norm_coe_le_norm (η - ξ) y
        _ = dist η ξ := (dist_eq_norm η ξ).symm
        _ < δ₀ := hη
        _ ≤ δ x := Finset.inf'_le δ hxs
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine Filter.mem_of_superset Filter.univ_mem ?_
      intro η _ y
      have hyU : y ∈ ⋃ x ∈ (∅ : Finset M), U x := hs (Set.mem_univ y)
      simp at hyU
  · intro M _ _ E F _ _ _ _ O hO f
    rw [continuous_iff_continuousAt]
    intro ξ
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hstep : ∀ x : M, ∃ U ∈ nhds x, ∃ δ > 0, ∀ y ∈ U, ∀ v : E,
        (hvO : (y, v) ∈ O) → ‖v - ξ.1 y‖ < δ → ‖f ⟨(y, v), hvO⟩ - f ⟨(y, ξ.1 y), ξ.2 y⟩‖ < ε / 2 := by
      intro x
      have hfcont : ContinuousAt f ⟨(x, ξ.1 x), ξ.2 x⟩ := f.continuous.continuousAt
      have hmem1 : { p : O | ‖f p - f ⟨(x, ξ.1 x), ξ.2 x⟩‖ < ε / 4 } ∈ nhds ⟨(x, ξ.1 x), ξ.2 x⟩ := by
        have := hfcont.tendsto.eventually (Metric.ball_mem_nhds _ (by linarith : 0 < ε / 4))
        filter_upwards [this] with p hp
        rw [← dist_eq_norm]; exact hp
      rw [nhds_induced, Filter.mem_comap] at hmem1
      obtain ⟨W, hW, hWO⟩ := hmem1
      have hmem : W ∩ O ∈ nhds (x, ξ.1 x) := Filter.inter_mem hW (hO.mem_nhds (ξ.2 x))
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
      obtain ⟨U₁, hU₁, V, hV, hUV⟩ := hmem
      rw [Metric.mem_nhds_iff] at hV
      obtain ⟨r, hr, hball⟩ := hV
      have hcontξ : ∀ᶠ y in nhds x, ‖ξ.1 y - ξ.1 x‖ < r / 2 := by
        have := ξ.1.continuous.continuousAt.tendsto.eventually (Metric.ball_mem_nhds (ξ.1 x) (half_pos hr))
        filter_upwards [this] with y hy
        rw [← dist_eq_norm]; exact hy
      refine ⟨U₁ ∩ { y | ‖ξ.1 y - ξ.1 x‖ < r / 2 }, Filter.inter_mem hU₁ hcontξ, r / 2, half_pos hr, ?_⟩
      rintro y ⟨hy1, hy2⟩ v hvO hv
      have h1 : ‖f ⟨(y, v), hvO⟩ - f ⟨(x, ξ.1 x), ξ.2 x⟩‖ < ε / 4 := by
        apply hWO
        exact (hUV ⟨hy1, hball (by
          rw [Metric.mem_ball, dist_eq_norm]
          calc ‖v - ξ.1 x‖ = ‖(v - ξ.1 y) + (ξ.1 y - ξ.1 x)‖ := by congr 1; abel
            _ ≤ ‖v - ξ.1 y‖ + ‖ξ.1 y - ξ.1 x‖ := norm_add_le _ _
            _ < r / 2 + r / 2 := add_lt_add hv hy2
            _ = r := add_halves r)⟩).1
      have h2 : ‖f ⟨(y, ξ.1 y), ξ.2 y⟩ - f ⟨(x, ξ.1 x), ξ.2 x⟩‖ < ε / 4 := by
        apply hWO
        exact (hUV ⟨hy1, hball (by
          rw [Metric.mem_ball, dist_eq_norm]
          have hy2' : ‖ξ.1 y - ξ.1 x‖ < r / 2 := hy2
          change ‖ξ.1 y - ξ.1 x‖ < r
          linarith)⟩).1
      calc ‖f ⟨(y, v), hvO⟩ - f ⟨(y, ξ.1 y), ξ.2 y⟩‖
          = ‖(f ⟨(y, v), hvO⟩ - f ⟨(x, ξ.1 x), ξ.2 x⟩) - (f ⟨(y, ξ.1 y), ξ.2 y⟩ - f ⟨(x, ξ.1 x), ξ.2 x⟩)‖ := by
            congr 1; abel
        _ ≤ ‖f ⟨(y, v), hvO⟩ - f ⟨(x, ξ.1 x), ξ.2 x⟩‖ +
            ‖f ⟨(y, ξ.1 y), ξ.2 y⟩ - f ⟨(x, ξ.1 x), ξ.2 x⟩‖ := norm_sub_le _ _
        _ < ε / 4 + ε / 4 := add_lt_add h1 h2
        _ = ε / 2 := by ring
    choose U hU δ hδ hspec using hstep
    obtain ⟨s, _, hs⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ => hU x)
    by_cases hne : s.Nonempty
    · let δ₀ := s.inf' hne δ
      have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff hne).mpr (fun x _ => hδ x)
      refine ⟨δ₀, hδ₀, fun η hη => ?_⟩
      rw [dist_eq_norm]
      have hle : ‖postcomp f η - postcomp f ξ‖ ≤ ε / 2 := by
        rw [ContinuousMap.norm_le _ (le_of_lt (half_pos hε))]
        intro y
        have hyU : y ∈ ⋃ x ∈ s, U x := hs (Set.mem_univ y)
        obtain ⟨x, hxs, hyx⟩ := Set.mem_iUnion₂.mp hyU
        apply le_of_lt
        apply hspec x y hyx (η.1 y) (η.2 y)
        calc ‖η.1 y - ξ.1 y‖ = ‖(η.1 - ξ.1) y‖ := rfl
          _ ≤ ‖η.1 - ξ.1‖ := ContinuousMap.norm_coe_le_norm (η.1 - ξ.1) y
          _ = dist η ξ := (dist_eq_norm η.1 ξ.1).symm
          _ < δ₀ := hη
          _ ≤ δ x := Finset.inf'_le δ hxs
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine ⟨1, one_pos, fun η _ => ?_⟩
      have hEq : postcomp f η = postcomp f ξ := by
        ext y
        have hyU : y ∈ ⋃ x ∈ (∅ : Finset M), U x := hs (Set.mem_univ y)
        simp at hyU
      rw [hEq, dist_self]; exact hε

import OMAStatements.S_mo_91483

-- Problem: Existence of a 6-vertex rigid (asymmetric) simple graph (MathOverflow 91483)
-- Upstream: statements/mo-91483.lean (declaration OMA.S_mo_91483.main)
-- Credit: @yhay81

namespace OMA.P_mo_91483

private def adj6 (u v : Fin 6) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 2 && v == 3) || (u == 3 && v == 2) ||
  (u == 3 && v == 4) || (u == 4 && v == 3) ||
  (u == 2 && v == 5) || (u == 5 && v == 2) ||
  (u == 3 && v == 5) || (u == 5 && v == 3)

private def G6 : SimpleGraph (Fin 6) where
  Adj u v := adj6 u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel G6.Adj := fun u v =>
  inferInstanceAs (Decidable (adj6 u v = true))

private def deg6 (u : Fin 6) : ℕ :=
  (Finset.univ.filter (fun w => G6.Adj u w)).card

private lemma deg6_map (φ : G6 ≃g G6) (u : Fin 6) : deg6 (φ u) = deg6 u := by
  unfold deg6
  refine Finset.card_bij (fun w _ => φ.symm w) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have := φ.map_rel_iff.1 (by simpa using hw : G6.Adj (φ u) (φ (φ.symm w)))
    exact this
  · intro w₁ _ w₂ _ h
    exact φ.symm.injective h
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨φ w, ?_, φ.symm_apply_apply w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact φ.map_rel_iff.2 hw

end OMA.P_mo_91483

open OMA.S_mo_91483 OMA.P_mo_91483 in
theorem OMA.solution : type_of% @OMA.S_mo_91483.main := by
  refine ⟨G6, fun φ => ?_⟩
  have hdeg0 : deg6 (φ 0) = 1 := deg6_map φ 0
  have hdeg1 : deg6 (φ 1) = 2 := deg6_map φ 1
  have hdeg2 : deg6 (φ 2) = 3 := deg6_map φ 2
  have hdeg3 : deg6 (φ 3) = 3 := deg6_map φ 3
  have hdeg4 : deg6 (φ 4) = 1 := deg6_map φ 4
  have hdeg5 : deg6 (φ 5) = 2 := deg6_map φ 5
  have h0_cases : φ 0 = 0 ∨ φ 0 = 4 := by
    have : ∀ x : Fin 6, deg6 x = 1 → x = 0 ∨ x = 4 := by decide
    exact this (φ 0) hdeg0
  have h1_cases : φ 1 = 1 ∨ φ 1 = 5 := by
    have : ∀ x : Fin 6, deg6 x = 2 → x = 1 ∨ x = 5 := by decide
    exact this (φ 1) hdeg1
  have h2_cases : φ 2 = 2 ∨ φ 2 = 3 := by
    have : ∀ x : Fin 6, deg6 x = 3 → x = 2 ∨ x = 3 := by decide
    exact this (φ 2) hdeg2
  have h3_cases : φ 3 = 2 ∨ φ 3 = 3 := by
    have : ∀ x : Fin 6, deg6 x = 3 → x = 2 ∨ x = 3 := by decide
    exact this (φ 3) hdeg3
  have h4_cases : φ 4 = 0 ∨ φ 4 = 4 := by
    have : ∀ x : Fin 6, deg6 x = 1 → x = 0 ∨ x = 4 := by decide
    exact this (φ 4) hdeg4
  have h5_cases : φ 5 = 1 ∨ φ 5 = 5 := by
    have : ∀ x : Fin 6, deg6 x = 2 → x = 1 ∨ x = 5 := by decide
    exact this (φ 5) hdeg5
  have h01 : G6.Adj (φ 0) (φ 1) := φ.map_rel_iff.2 (by decide : G6.Adj 0 1)
  have h12 : G6.Adj (φ 1) (φ 2) := φ.map_rel_iff.2 (by decide : G6.Adj 1 2)
  have hφ0 : φ 0 = 0 := by
    rcases h0_cases with h0 | h0 <;> rcases h1_cases with h1 | h1
    · exact h0
    · rw [h0, h1] at h01; exact absurd h01 (by decide)
    · rw [h0, h1] at h01; exact absurd h01 (by decide)
    · rw [h0, h1] at h01; exact absurd h01 (by decide)
  have hφ1 : φ 1 = 1 := by
    rcases h1_cases with h1 | h1
    · exact h1
    · rw [hφ0, h1] at h01; exact absurd h01 (by decide)
  have hφ2 : φ 2 = 2 := by
    rcases h2_cases with h2 | h2
    · exact h2
    · rw [hφ1, h2] at h12; exact absurd h12 (by decide)
  have hφ3 : φ 3 = 3 := by
    rcases h3_cases with h3 | h3
    · exfalso; exact absurd (φ.injective (h3.trans hφ2.symm)) (by decide)
    · exact h3
  have hφ4 : φ 4 = 4 := by
    rcases h4_cases with h4 | h4
    · exfalso; exact absurd (φ.injective (h4.trans hφ0.symm)) (by decide)
    · exact h4
  have hφ5 : φ 5 = 5 := by
    rcases h5_cases with h5 | h5
    · exfalso; exact absurd (φ.injective (h5.trans hφ1.symm)) (by decide)
    · exact h5
  apply RelIso.ext
  rintro ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact hφ0
  | 1, _ => exact hφ1
  | 2, _ => exact hφ2
  | 3, _ => exact hφ3
  | 4, _ => exact hφ4
  | 5, _ => exact hφ5

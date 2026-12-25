import OMAStatements.S_mo_90824
import Mathlib

open OMA.S_mo_90824 in
theorem OMA.solution : type_of% @OMA.S_mo_90824.main := by
  let S : Set ℝ := {r : ℝ | ∃ p : Fin 4 → ℝ × ℝ, IsConvexQuad p ∧ r = maxTri p / area4 p}
  have hge : ∀ r ∈ S, (1 / 2 : ℝ) ≤ r := by
    rintro r ⟨p, ⟨h0, h1, h2, h3⟩, rfl⟩
    have ha1 : area4 p = (cross (p 0) (p 1) (p 2) + cross (p 0) (p 2) (p 3)) / 2 := by
      unfold area4 cross; ring
    have ha2 : area4 p = (cross (p 1) (p 2) (p 3) + cross (p 1) (p 3) (p 0)) / 2 := by
      unfold area4 cross; ring
    have heq023 : cross (p 0) (p 2) (p 3) = cross (p 2) (p 3) (p 0) := by
      unfold cross; ring
    have hpos : 0 < area4 p := by rw [ha1, heq023]; linarith
    have hm1 : cross (p 0) (p 1) (p 2) / 2 ≤ maxTri p := by
      unfold maxTri triArea
      have : cross (p 0) (p 1) (p 2) / 2 ≤ |cross (p 0) (p 1) (p 2)| / 2 := by
        gcongr; exact le_abs_self _
      exact le_trans this (le_trans (le_max_left _ _) (le_max_left _ _))
    have hm2 : cross (p 0) (p 2) (p 3) / 2 ≤ maxTri p := by
      unfold maxTri triArea
      have : cross (p 0) (p 2) (p 3) / 2 ≤ |cross (p 0) (p 2) (p 3)| / 2 := by
        gcongr; exact le_abs_self _
      exact le_trans this (le_trans (le_max_left _ _) (le_max_right _ _))
    have hhalf : area4 p / 2 ≤ maxTri p := by rw [ha1]; linarith
    rw [le_div_iff₀ hpos]
    linarith
  have hmem : (1 / 2 : ℝ) ∈ S := by
    let sq : Fin 4 → ℝ × ℝ := ![(0, 0), (1, 0), (1, 1), (0, 1)]
    have h0 : sq 0 = (0, 0) := rfl
    have h1 : sq 1 = (1, 0) := rfl
    have h2 : sq 2 = (1, 1) := rfl
    have h3 : sq 3 = (0, 1) := rfl
    refine ⟨sq, ?_, ?_⟩
    · unfold IsConvexQuad cross; rw [h0, h1, h2, h3]; norm_num
    · unfold maxTri triArea area4 cross; rw [h0, h1, h2, h3]; norm_num
  exact le_antisymm (csInf_le ⟨1 / 2, hge⟩ hmem) (le_csInf ⟨1 / 2, hmem⟩ hge)

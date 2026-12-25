import OMAStatements.S_mo_128476
import Mathlib

open OMA.S_mo_128476

theorem OMA.solution : type_of% @OMA.S_mo_128476.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g n hstab
    unfold modDim
    exact ⟨by omega, ⟨fun h => by omega, fun ⟨hg, hn⟩ => by omega⟩,
      ⟨fun h => by omega, fun h => by rcases h with ⟨hg, hn⟩ | ⟨hg, hn⟩ <;> omega⟩⟩
  · intro g₁ g₂ n₁ n₂; unfold modDim; omega
  · intro g n; unfold modDim; omega
  · intro g hg
    have hpos : (0 : ℚ) < (g : ℚ) + 1 := by
      have : (0 : ℚ) ≤ (g : ℚ) := by exact_mod_cast hg
      linarith
    have hdiff : (13 : ℚ) / 2 - bnSlope (g : ℚ) = ((g : ℚ) - 23) / (2 * ((g : ℚ) + 1)) := by
      unfold bnSlope; field_simp [hpos.ne']; ring
    have hdiff2 : (13 : ℚ) - 2 * bnSlope (g : ℚ) = ((g : ℚ) - 23) / ((g : ℚ) + 1) := by
      unfold bnSlope; field_simp [hpos.ne']; ring
    refine ⟨hdiff, ?_, ?_⟩
    · constructor
      · intro h
        have : 0 < ((g : ℚ) - 23) / (2 * ((g : ℚ) + 1)) := by linarith
        have hg23 : (23 : ℚ) < (g : ℚ) := by
          have := (div_pos_iff_of_pos_right (by positivity : 0 < 2 * ((g : ℚ) + 1))).mp this
          linarith
        have : (23 : ℤ) < g := by exact_mod_cast hg23
        omega
      · intro h
        have hg24 : (24 : ℚ) ≤ (g : ℚ) := by exact_mod_cast h
        have : 0 < ((g : ℚ) - 23) / (2 * ((g : ℚ) + 1)) :=
          div_pos (by linarith) (by positivity)
        linarith
    · constructor
      · intro h
        rw [hdiff2] at h
        have hg23 : (23 : ℚ) < (g : ℚ) := by
          have := (div_pos_iff_of_pos_right hpos).mp h
          linarith
        have : (23 : ℤ) < g := by exact_mod_cast hg23
        omega
      · intro h
        rw [hdiff2]
        have hg24 : (24 : ℚ) ≤ (g : ℚ) := by exact_mod_cast h
        exact div_pos (by linarith) hpos
  · exact ⟨by unfold bnSlope; norm_num, by unfold bnSlope; norm_num⟩

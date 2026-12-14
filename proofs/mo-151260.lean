import OMAStatements.S_mo_151260
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

open OMA.S_mo_151260

theorem OMA.solution : type_of% @OMA.S_mo_151260.main := by
  intro G _ hna
  push Not at hna
  obtain ⟨x, y, hxy⟩ := hna
  have hx1 : x ≠ 1 := by
    rintro rfl
    simp at hxy
  refine ⟨Subgroup.zpowers x, ?_, ?_⟩
  · intro hbot
    have hxmem : x ∈ Subgroup.zpowers x := Subgroup.mem_zpowers x
    rw [hbot, Subgroup.mem_bot] at hxmem
    exact hx1 hxmem
  · intro htop
    have hxmem : x ∈ Subgroup.zpowers x := Subgroup.mem_zpowers x
    have hymem : y ∈ Subgroup.zpowers x := by rw [htop]; trivial
    rcases Subgroup.mem_zpowers_iff.mp hymem with ⟨k, rfl⟩
    apply hxy
    simpa using zpow_mul_comm x 1 k

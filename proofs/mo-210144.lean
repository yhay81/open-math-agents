import OMAStatements.S_mo_210144
import Mathlib

open OMA.S_mo_210144 in
theorem OMA.solution : type_of% @OMA.S_mo_210144.main := by
  have hlcm : (Finset.Icc 1 4).lcm id = 12 := by decide
  rw [hlcm]
  ext q
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, d, hd, rfl⟩
    have hle : d ≤ 12 := Nat.le_of_dvd (by norm_num) hd
    interval_cases d
    all_goals first | exact absurd hd (by decide) | exact absurd hq (by decide) | simp
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨by norm_num, 1, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 2, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 4, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 6, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, 12, by norm_num, by norm_num⟩

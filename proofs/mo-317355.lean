import OMAStatements.S_mo_317355
import Mathlib

open OMA.S_mo_317355

theorem OMA.solution : type_of% @OMA.S_mo_317355.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N _ m X KZ i hsum
    dsimp only
    have hsplit : X i + ∑ j ∈ Finset.univ.erase i, X j = 0 := by
      rw [Finset.add_sum_erase Finset.univ X (Finset.mem_univ i)]
      exact hsum
    have hneg : X i = -(∑ j ∈ Finset.univ.erase i, X j) := eq_neg_of_add_eq_zero_left hsplit
    refine ⟨hneg, ?_, ?_⟩
    · rw [add_assoc, hsplit, add_zero]
    · intro hK; rw [hK, zero_add, hsplit]
  · intro N _ m X i hsum KXi hK
    rw [hK, Finset.add_sum_erase Finset.univ X (Finset.mem_univ i)]
    exact hsum
  · intro d hd
    refine ⟨by ring, by omega, fun m hm => by nlinarith⟩
  · intro PX PY hle
    exact ⟨fun hY m hm => le_trans (hle m hm) (hY m hm),
           fun ⟨m, hm, h1⟩ => ⟨m, hm, le_trans h1 (hle m hm)⟩⟩

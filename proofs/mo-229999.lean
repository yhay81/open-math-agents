import OMAStatements.S_mo_229999
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_229999.main := by
  intro S _ I R A B hR hA hB hB' hAB
  refine ⟨insert B (R.erase A), ?_, ?_, ?_, ?_, ?_⟩
  · intro X hX
    rcases Finset.mem_insert.mp hX with rfl | hX'
    · exact hB
    · exact hR (Finset.mem_of_mem_erase hX')
  · rw [Finset.card_insert_of_notMem (fun h => hB' (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hA]
    exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨A, hA⟩)
  · intro hA'
    rcases Finset.mem_insert.mp hA' with hEq | hErase
    · exact hB' (hEq ▸ hA)
    · exact (Finset.notMem_erase A R) hErase
  · exact Finset.mem_insert_self B _
  · intro x hx
    obtain ⟨C, hCR, hxC⟩ := Finset.mem_biUnion.mp hx
    by_cases hCA : C = A
    · subst hCA
      exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_insert_self B _, hAB hxC⟩
    · exact Finset.mem_biUnion.mpr
        ⟨C, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hCA, hCR⟩), hxC⟩

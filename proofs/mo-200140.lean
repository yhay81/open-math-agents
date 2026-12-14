import OMAStatements.S_mo_200140
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

open OMA.S_mo_200140

theorem OMA.solution : type_of% @OMA.S_mo_200140.main := by
  constructor
  · intro A K _ _ hIC _ _ _ B hB hInt
    apply hB
    apply le_antisymm _ bot_le
    intro x hx
    have hxInt : IsIntegral A x := by
      have := hInt.isIntegral ⟨x, hx⟩
      exact this.map B.val
    obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff K).1 hIC hxInt
    rw [Algebra.mem_bot]
    exact ⟨a, ha⟩
  · intro A B _ _ _ P hP hPB hFF
    apply hP
    have hcomap : (P.map (algebraMap A B)).comap (algebraMap A B) = P :=
      Ideal.comap_map_eq_self_of_faithfullyFlat P
    rw [← hcomap, hPB, Ideal.comap_top]

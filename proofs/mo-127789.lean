import OMAStatements.S_mo_127789
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_127789.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro Cl _ Pic
    constructor
    · intro D
      constructor <;> rintro ⟨n, hn, h⟩
      · refine ⟨n, hn, ?_⟩
        rw [← QuotientAddGroup.mk_nsmul]
        exact (QuotientAddGroup.eq_zero_iff _).mpr h
      · refine ⟨n, hn, ?_⟩
        rw [← QuotientAddGroup.mk_nsmul] at h
        exact (QuotientAddGroup.eq_zero_iff _).mp h
    · refine ⟨{
        carrier := {D | ∃ n : ℕ, 1 ≤ n ∧ n • D ∈ Pic}
        add_mem' := fun {a b} ⟨n, hn, ha⟩ ⟨m, hm, hb⟩ ↦ by
          refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
          rw [nsmul_add]
          refine add_mem ?_ ?_
          · rw [mul_nsmul]; exact nsmul_mem ha m
          · rw [mul_comm n m, mul_nsmul]; exact nsmul_mem hb n
        zero_mem' := ⟨1, le_rfl, by simp⟩
        neg_mem' := fun {a} ⟨n, hn, ha⟩ ↦ ⟨n, hn, by rw [smul_neg]; exact neg_mem ha⟩ },
        fun D hD ↦ ⟨1, le_rfl, by simpa using hD⟩, fun _ ↦ Iff.rfl⟩
  · rintro ⟨n, hn, h⟩
    rw [AddSubgroup.mem_bot] at h
    simp at h
    omega
  · intro D
    refine ⟨2, by omega, ?_⟩
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨D, by simp [mul_comm]⟩

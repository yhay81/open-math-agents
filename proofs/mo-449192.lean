import OMAStatements.S_mo_449192
import Mathlib

open OMA.S_mo_449192

theorem OMA.solution : type_of% @OMA.S_mo_449192.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ι M _ c i j
    have hii : c.1 i i = 0 := by
      have h := c.2 i i i
      simpa using h
    have hji : c.1 j i = -c.1 i j := by
      have h := c.2 i j i
      rw [hii] at h
      exact eq_neg_of_add_eq_zero_right h
    exact ⟨hii, hji⟩
  · intro ι ι' M _ ρ
    refine ⟨?_, ?_⟩
    · constructor
      · intro h0 c
        have hc : resH1 (M := M) ρ (QuotientAddGroup.mk c) = 0 := by
          rw [h0]; rfl
        exact (QuotientAddGroup.eq_zero_iff _).mp hc
      · intro htriv
        ext c
        change QuotientAddGroup.mk (pullCocycle ρ c) = 0
        exact (QuotientAddGroup.eq_zero_iff _).mpr (htriv c)
    · intro hsub q
      exact ⟨0, Subsingleton.elim _ _⟩
  · intro ι M _
    ext c
    rfl
  · intro A B C _ _ _ r1 r2
    intro p
    rintro ⟨a, b⟩
    exact sub_eq_zero

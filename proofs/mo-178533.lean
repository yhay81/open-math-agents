import OMAStatements.S_mo_178533
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_178533.main := by
  intro X J A E _ _ _ _ ι o q f ho hgen hq hf
  by_contra h
  push_neg at h
  have hzero : ∀ x : X, (f.comp q) (ι x) = 0 := by
    intro x
    have hx := h x
    simp only [ho, map_zero] at hx
    exact hx
  have hle : AddSubgroup.closure (Set.range ι) ≤ (f.comp q).ker := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    exact hzero x
  rw [hgen, top_le_iff] at hle
  obtain ⟨e1, e2, hne⟩ := exists_pair_ne E
  have hall : ∀ e : E, e = 0 := by
    intro e
    obtain ⟨a, rfl⟩ := hf e
    obtain ⟨j, rfl⟩ := hq a
    have hj : j ∈ (f.comp q).ker := by rw [hle]; trivial
    exact hj
  exact hne ((hall e1).trans (hall e2).symm)

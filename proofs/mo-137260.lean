import OMAStatements.S_mo_137260
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_137260.main := by
  intro R M _ _ _ v hv hmax
  have hann_iff : ∀ r : R,
      r ∈ Module.annihilator R (Submodule.span R ({v} : Set M)) ↔ r • v = 0 := by
    intro r
    rw [Module.mem_annihilator]
    constructor
    · intro h
      have := h ⟨v, Submodule.subset_span rfl⟩
      exact congrArg Subtype.val this
    · intro hr m
      apply Subtype.ext
      have hm := m.2
      rw [Submodule.mem_span_singleton] at hm
      rcases hm with ⟨c, hc⟩
      change r • m.1 = 0
      rw [← hc, smul_comm, hr, smul_zero]
  constructor
  · intro htop
    have h1 : (1 : R) ∈ Module.annihilator R (Submodule.span R ({v} : Set M)) := by
      rw [htop]; trivial
    have := (hann_iff 1).mp h1
    simp at this
    exact hv this
  · intro a b hab
    rw [hann_iff] at hab ⊢
    by_contra h
    push Not at h
    rcases h with ⟨ha, hb⟩
    rw [hann_iff] at hb
    have hsub : ∀ r : R, r • v = 0 → r • (a • v) = 0 := by
      intro r hr
      rw [smul_comm, hr, smul_zero]
    have hba : b • (a • v) = 0 := by
      rwa [mul_comm, mul_smul] at hab
    exact hb (hmax (a • v) ha hsub b hba)

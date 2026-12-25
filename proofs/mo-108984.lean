import OMAStatements.S_mo_108984
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_108984.main := by
  intro k _ V₁ V₂ _ _ _ _ W₁ W₂
  have hpure_hom : ∀ w₁ w₂ : ℤ, OMA.S_mo_108984.isPure w₁ W₁ → OMA.S_mo_108984.isPure w₂ W₂ →
      OMA.S_mo_108984.isPure (w₂ - w₁) (OMA.S_mo_108984.homFil W₁ W₂) := by
    intro w₁ w₂ ⟨h1l, h1g⟩ ⟨h2l, h2g⟩
    constructor
    · intro r hr
      rw [eq_bot_iff]
      intro f hf
      change f = 0
      ext v
      have hv : v ∈ W₁ w₁ := by rw [h1g w₁ le_rfl]; exact Submodule.mem_top
      have hfv := hf w₁ v hv
      rw [h2l (w₁ + r) (by omega), Submodule.mem_bot] at hfv
      rw [hfv, LinearMap.zero_apply]
    · intro r hr
      rw [eq_top_iff]
      intro f _ m v hv
      by_cases hm : m < w₁
      · rw [h1l m hm] at hv
        rw [(Submodule.mem_bot k).mp hv, map_zero]
        exact (W₂ (m + r)).zero_mem
      · rw [h2g (m + r) (by omega)]
        exact Submodule.mem_top
  refine ⟨?_, hpure_hom, ?_, ?_⟩
  · intro hmono r₁ r₂ hr f hf m v hv
    exact hmono (by omega : m + r₁ ≤ m + r₂) (hf m v hv)
  · intro w₁ w₂ hlt h1 h2
    exact (hpure_hom w₁ w₂ h1 h2).1 0 (by omega)
  · intro wt ⟨hl, hg⟩
    have hmem_snd : LinearMap.snd k k k ∈ OMA.S_mo_108984.homFil (OMA.S_mo_108984.nonPureFil k) (OMA.S_mo_108984.pureZeroFil k) (-1) := by
      intro m v hv
      unfold OMA.S_mo_108984.nonPureFil at hv
      unfold OMA.S_mo_108984.pureZeroFil
      by_cases hm0 : m < 0
      · rw [if_pos hm0] at hv
        rw [(Submodule.mem_bot k).mp hv, map_zero]
        exact Submodule.zero_mem _
      · rw [if_neg hm0] at hv
        by_cases hmeq : m = 0
        · subst hmeq
          rw [if_pos rfl, Submodule.mem_span_singleton] at hv
          rcases hv with ⟨c, rfl⟩
          simp
        · rw [if_neg hmeq] at hv
          rw [if_neg (by omega)]
          exact Submodule.mem_top
    have hnot_fst : LinearMap.fst k k k ∉ OMA.S_mo_108984.homFil (OMA.S_mo_108984.nonPureFil k) (OMA.S_mo_108984.pureZeroFil k) (-1) := by
      intro hfst
      have h10 : ((1 : k), (0 : k)) ∈ OMA.S_mo_108984.nonPureFil k 0 := by
        unfold OMA.S_mo_108984.nonPureFil
        simp only [lt_self_iff_false, ↓reduceIte]
        exact Submodule.subset_span rfl
      have hf := hfst 0 (1, 0) h10
      unfold OMA.S_mo_108984.pureZeroFil at hf
      have hlt0 : (0 : ℤ) + -1 < 0 := by omega
      rw [if_pos hlt0, Submodule.mem_bot] at hf
      simp at hf
    by_cases hle : wt ≤ -1
    · have htop := hg (-1) hle
      exact hnot_fst (htop ▸ Submodule.mem_top)
    · have hbot := hl (-1) (by omega)
      rw [hbot, Submodule.mem_bot] at hmem_snd
      have := congrArg (fun f : (k × k) →ₗ[k] k ↦ f (0, 1)) hmem_snd
      simp at this

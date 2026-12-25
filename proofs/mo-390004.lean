import OMAStatements.S_mo_390004
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_390004.main := by
  intro G _ _ F _ _ M _ _ _ _
  have hcard_ne : (Fintype.card G : F) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hinv : ∀ (v : M) (g : G), g • OMA.S_mo_390004.reynolds G F M v = OMA.S_mo_390004.reynolds G F M v := by
    intro v g
    change g • ((Fintype.card G : F)⁻¹ • ∑ h : G, h • v) = (Fintype.card G : F)⁻¹ • ∑ h : G, h • v
    rw [smul_comm, Finset.smul_sum]
    congr 1
    have hsum : (∑ h : G, g • (h • v)) = ∑ h : G, (g * h) • v := by
      refine Finset.sum_congr rfl fun h _ ↦ (mul_smul g h v).symm
    rw [hsum]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun k : G ↦ k • v)
  have hfix : ∀ v : M, (∀ g : G, g • v = v) → OMA.S_mo_390004.reynolds G F M v = v := by
    intro v hv
    change (Fintype.card G : F)⁻¹ • ∑ g : G, g • v = v
    have hsum : (∑ g : G, g • v) = ∑ _g : G, v := Finset.sum_congr rfl fun g _ ↦ hv g
    rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul F, smul_smul,
      inv_mul_cancel₀ hcard_ne, one_smul]
  have hidem : ∀ v : M, OMA.S_mo_390004.reynolds G F M (OMA.S_mo_390004.reynolds G F M v) =
      OMA.S_mo_390004.reynolds G F M v := fun v ↦ hfix _ (hinv v)
  have hright : ∀ (h : G) (v : M), OMA.S_mo_390004.reynolds G F M (h • v) = OMA.S_mo_390004.reynolds G F M v := by
    intro h v
    change (Fintype.card G : F)⁻¹ • ∑ g : G, g • (h • v) = (Fintype.card G : F)⁻¹ • ∑ g : G, g • v
    congr 1
    have hsum : (∑ g : G, g • (h • v)) = ∑ g : G, (g * h) • v :=
      Finset.sum_congr rfl fun g _ ↦ (mul_smul g h v).symm
    rw [hsum]
    exact Equiv.sum_comp (Equiv.mulRight h) (fun k : G ↦ k • v)
  refine ⟨hinv, hfix, hidem, hright, ?_, ?_⟩
  · rw [disjoint_iff]
    ext v
    simp only [Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_bot]
    constructor
    · rintro ⟨hf, hk⟩
      have := hfix v hf
      rw [hk] at this
      exact this.symm
    · rintro rfl
      exact ⟨fun g ↦ smul_zero g, map_zero _⟩
  · rw [codisjoint_iff]
    ext v
    simp only [Submodule.mem_sup, LinearMap.mem_ker, Submodule.mem_top, iff_true]
    refine ⟨OMA.S_mo_390004.reynolds G F M v, hinv v,
      v - OMA.S_mo_390004.reynolds G F M v, ?_, add_sub_cancel _ _⟩
    rw [map_sub, hidem v, sub_self]

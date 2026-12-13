import OMAStatements.S_mo_203174
import Mathlib

open OMA.S_mo_203174

theorem OMA.solution : type_of% @OMA.S_mo_203174.main := by
  intro X Γ _ _ φ
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap, augSubgroup, Subgroup.closure_le]
    rintro _ ⟨γ, x, rfl⟩
    have hm := Subgroup.commutator_mem_commutator
      (Subgroup.mem_top (SemidirectProduct.inr γ : X ⋊[φ] Γ))
      (Subgroup.mem_top (SemidirectProduct.inl x : X ⋊[φ] Γ))
    rw [commutatorElement_def] at hm
    have h : (SemidirectProduct.inl (φ γ x * x⁻¹) : X ⋊[φ] Γ) =
        SemidirectProduct.inr γ * SemidirectProduct.inl x * (SemidirectProduct.inr γ)⁻¹ *
          (SemidirectProduct.inl x)⁻¹ := by
      ext <;> simp
    change _ ∈ commutator (X ⋊[φ] Γ)
    rw [h, commutator_def]
    exact hm
  · rw [commutator_def, Subgroup.commutator_le]
    rintro a - b -
    refine ⟨(φ a.right b.left * b.left⁻¹) * (φ b.right a.left * a.left⁻¹)⁻¹,
      Subgroup.mul_mem _ (Subgroup.subset_closure ⟨_, _, rfl⟩)
        (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨_, _, rfl⟩)), ?_⟩
    have hc : ∀ y, φ a.right (φ b.right y) = φ b.right (φ a.right y) := fun y => by
      rw [← MulAut.mul_apply, ← map_mul, mul_comm, map_mul, MulAut.mul_apply]
    ext
    · simp [commutatorElement_def, hc]
      ac_rfl
    · simp [commutatorElement_def, mul_comm]

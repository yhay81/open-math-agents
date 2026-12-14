import OMAStatements.S_mo_136381
import Mathlib.GroupTheory.SemidirectProduct

theorem OMA.solution : type_of% @OMA.S_mo_136381.main := by
  intro G _ N H hN hdisj
  let conjAut : H → MulAut N := fun h =>
    { toFun := fun n => ⟨(h : G) * (n : G) * (h : G)⁻¹, hN.conj_mem n.1 n.2 h.1⟩
      invFun := fun n => ⟨(h : G)⁻¹ * (n : G) * (h : G), by
        simpa [inv_inv] using hN.conj_mem n.1 n.2 (h : G)⁻¹⟩
      left_inv := fun n => by ext; simp [mul_assoc]
      right_inv := fun n => by ext; simp [mul_assoc]
      map_mul' := fun a b => by ext; simp [mul_assoc] }
  let φ : H →* MulAut N :=
    { toFun := conjAut
      map_one' := by ext n; simp [conjAut]
      map_mul' := fun h₁ h₂ => by ext n; simp [conjAut, mul_assoc] }
  have hφ : ∀ (h : H) (n : N), ((φ h n : N) : G) = (h : G) * (n : G) * (h : G)⁻¹ :=
    fun _ _ => rfl
  let f : SemidirectProduct N H φ →* G :=
    SemidirectProduct.lift N.subtype H.subtype (fun h => by
      ext n
      simp [hφ, mul_assoc])
  have hf_apply : ∀ (n : N) (h : H), f ⟨n, h⟩ = (n : G) * (h : G) := by
    intro n h
    have hmul : (⟨n, h⟩ : SemidirectProduct N H φ) =
        SemidirectProduct.inl n * SemidirectProduct.inr h := by
      ext <;> simp
    rw [hmul, map_mul]
    simp [f]
  have hf_inj : Function.Injective f := by
    rintro ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ heq
    rw [hf_apply, hf_apply] at heq
    have h1 : (n₂ : G)⁻¹ * (n₁ : G) = (h₂ : G) * (h₁ : G)⁻¹ := by
      calc (n₂ : G)⁻¹ * (n₁ : G)
          = (n₂ : G)⁻¹ * ((n₁ : G) * (h₁ : G)) * (h₁ : G)⁻¹ := by simp [mul_assoc]
        _ = (n₂ : G)⁻¹ * ((n₂ : G) * (h₂ : G)) * (h₁ : G)⁻¹ := by rw [heq]
        _ = (h₂ : G) * (h₁ : G)⁻¹ := by simp
    have hmem : (n₂ : G)⁻¹ * (n₁ : G) ∈ N ⊓ H :=
      ⟨N.mul_mem (N.inv_mem n₂.2) n₁.2, h1 ▸ H.mul_mem h₂.2 (H.inv_mem h₁.2)⟩
    rw [hdisj, Subgroup.mem_bot] at hmem
    have hn : n₁ = n₂ := by
      ext
      exact (inv_mul_eq_one.mp hmem).symm
    have hh : h₁ = h₂ := by
      ext
      rw [hmem] at h1
      exact (mul_inv_eq_one.mp h1.symm).symm
    subst hn hh
    rfl
  have hf_mem : ∀ x, f x ∈ N ⊔ H := by
    rintro ⟨n, h⟩
    rw [hf_apply]
    exact (N ⊔ H).mul_mem ((le_sup_left : N ≤ N ⊔ H) n.2) ((le_sup_right : H ≤ N ⊔ H) h.2)
  have hrange : N ⊔ H ≤ f.range := by
    refine sup_le ?_ ?_
    · intro n hn
      exact ⟨⟨⟨n, hn⟩, 1⟩, by rw [hf_apply]; simp⟩
    · intro h hh
      exact ⟨⟨1, ⟨h, hh⟩⟩, by rw [hf_apply]; simp⟩
  let g : SemidirectProduct N H φ →* ↥(N ⊔ H) := f.codRestrict (N ⊔ H) hf_mem
  have hg_bij : Function.Bijective g := by
    constructor
    · intro x y hxy
      exact hf_inj (congrArg Subtype.val hxy)
    · rintro ⟨z, hz⟩
      obtain ⟨x, hx⟩ := hrange hz
      exact ⟨x, Subtype.ext hx⟩
  let e : SemidirectProduct N H φ ≃* ↥(N ⊔ H) := MulEquiv.ofBijective g hg_bij
  refine ⟨φ, e, hφ, fun n h => ?_⟩
  exact hf_apply n h

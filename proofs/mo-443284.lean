import OMAStatements.S_mo_443284
import Mathlib.LinearAlgebra.Basis.VectorSpace

open scoped TensorProduct

private lemma exists_linear_eval_one {k A : Type} [Field k] [Ring A] [Algebra k A] [Nontrivial A] :
    ∃ f : A →ₗ[k] k, f 1 = 1 := by
  let b := Module.Basis.ofVectorSpace k A
  have hne : b.repr (1 : A) ≠ 0 := by
    intro h0
    exact one_ne_zero (b.repr.injective (h0.trans (map_zero b.repr).symm))
  have hex : ∃ i, b.repr (1 : A) i ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Finsupp.ext h)
  obtain ⟨i, hi⟩ := hex
  refine ⟨(b.repr (1 : A) i)⁻¹ • b.coord i, ?_⟩
  simp only [LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul, inv_mul_cancel₀ hi]

theorem OMA.solution : type_of% @OMA.S_mo_443284.main := by
  intro k A₁ A₂ _ _ _ _ _ _ _
  let Φ : ((A₁ ≃ₐ[k] A₁) × (A₂ ≃ₐ[k] A₂)) →* ((A₁ ⊗[k] A₂) ≃ₐ[k] (A₁ ⊗[k] A₂)) := {
    toFun := fun p => Algebra.TensorProduct.congr p.1 p.2
    map_one' := by
      apply AlgEquiv.ext
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a₁ a₂ => rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    map_mul' := fun p q => by
      apply AlgEquiv.ext
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a₁ a₂ => rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy]
  }
  refine ⟨Φ, ?_, fun _ _ => rfl⟩
  rintro ⟨φ₁, φ₂⟩ ⟨ψ₁, ψ₂⟩ heq
  obtain ⟨f₂, hf₂⟩ := exists_linear_eval_one (k := k) (A := A₂)
  obtain ⟨f₁, hf₁⟩ := exists_linear_eval_one (k := k) (A := A₁)
  let proj₁ : A₁ ⊗[k] A₂ →ₗ[k] A₁ :=
    TensorProduct.lift (LinearMap.mk₂ k (fun (a₁ : A₁) (a₂ : A₂) => f₂ a₂ • a₁)
      (fun a₁ b₁ a₂ => smul_add _ _ _)
      (fun c a₁ a₂ => smul_comm _ _ _)
      (fun a₁ a₂ b₂ => by rw [map_add, add_smul])
      (fun c a₁ a₂ => by rw [map_smul, smul_eq_mul, mul_smul]))
  let proj₂ : A₁ ⊗[k] A₂ →ₗ[k] A₂ :=
    TensorProduct.lift (LinearMap.mk₂ k (fun (a₁ : A₁) (a₂ : A₂) => f₁ a₁ • a₂)
      (fun a₁ b₁ a₂ => by rw [map_add, add_smul])
      (fun c a₁ a₂ => by rw [map_smul, smul_eq_mul, mul_smul])
      (fun a₁ a₂ b₂ => smul_add _ _ _)
      (fun c a₁ a₂ => smul_comm _ _ _))
  have h1 : φ₁ = ψ₁ := by
    ext a₁
    have h := congrArg (fun e => proj₁ (e (a₁ ⊗ₜ[k] (1 : A₂)))) heq
    change proj₁ (φ₁ a₁ ⊗ₜ[k] φ₂ 1) = proj₁ (ψ₁ a₁ ⊗ₜ[k] ψ₂ 1) at h
    simp only [map_one, proj₁, TensorProduct.lift.tmul, LinearMap.mk₂_apply, hf₂, one_smul] at h
    exact h
  have h2 : φ₂ = ψ₂ := by
    ext a₂
    have h := congrArg (fun e => proj₂ (e ((1 : A₁) ⊗ₜ[k] a₂))) heq
    change proj₂ (φ₁ 1 ⊗ₜ[k] φ₂ a₂) = proj₂ (ψ₁ 1 ⊗ₜ[k] ψ₂ a₂) at h
    simp only [map_one, proj₂, TensorProduct.lift.tmul, LinearMap.mk₂_apply, hf₁, one_smul] at h
    exact h
  rw [h1, h2]

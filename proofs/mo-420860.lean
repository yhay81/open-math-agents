import OMAStatements.S_mo_420860
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

-- Problem: Fiber bundle orientability vs manifold orientability (MathOverflow 420860)
-- Credit: @yhay81

namespace OMA.P420860

private lemma fibered_fderiv_det {m f : ℕ}
    (ψ : (Fin m → ℝ) → (Fin m → ℝ))
    (g : (Fin m → ℝ) → (Fin f → ℝ) → (Fin f → ℝ))
    (x : Fin m → ℝ) (y : Fin f → ℝ)
    (L : ((Fin m → ℝ) × (Fin f → ℝ)) →L[ℝ] ((Fin m → ℝ) × (Fin f → ℝ)))
    (A : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (D : (Fin f → ℝ) →L[ℝ] (Fin f → ℝ))
    (hL : HasFDerivAt (fun p : (Fin m → ℝ) × (Fin f → ℝ) => (ψ p.1, g p.1 p.2)) L (x, y))
    (hA : HasFDerivAt ψ A x)
    (hD : HasFDerivAt (g x) D y) :
    LinearMap.det L.toLinearMap =
      LinearMap.det A.toLinearMap * LinearMap.det D.toLinearMap := by
  have hfst : ∀ v w, (L (v, w)).1 = A v := by
    have h1 : HasFDerivAt (fun p : (Fin m → ℝ) × (Fin f → ℝ) => ψ p.1)
        ((ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin f → ℝ)).comp L) (x, y) :=
      (ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin f → ℝ)).hasFDerivAt.comp (x, y) hL
    have h2 : HasFDerivAt (fun p : (Fin m → ℝ) × (Fin f → ℝ) => ψ p.1)
        (A.comp (ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin f → ℝ))) (x, y) :=
      hA.comp (x, y) (ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin f → ℝ)).hasFDerivAt
    have heq := h1.unique h2
    intro v w
    exact congrArg (fun T => T (v, w)) heq
  have hsnd : ∀ w, (L (0, w)).2 = D w := by
    have hprod :
        ContinuousLinearMap.prod (0 : (Fin f → ℝ) →L[ℝ] (Fin m → ℝ))
          (ContinuousLinearMap.id ℝ (Fin f → ℝ)) =
          ContinuousLinearMap.inr ℝ (Fin m → ℝ) (Fin f → ℝ) := by
      ext w <;> simp
    have hinc : HasFDerivAt (fun w : Fin f → ℝ => (x, w))
        (ContinuousLinearMap.inr ℝ (Fin m → ℝ) (Fin f → ℝ)) y := by
      rw [← hprod]
      exact (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
    have h1 : HasFDerivAt (fun w : Fin f → ℝ => g x w)
        ((ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin f → ℝ)).comp
          (L.comp (ContinuousLinearMap.inr ℝ (Fin m → ℝ) (Fin f → ℝ)))) y :=
      (ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin f → ℝ)).hasFDerivAt.comp y (hL.comp y hinc)
    have heq := h1.unique hD
    intro w
    exact congrArg (fun T => T w) heq
  let b₁ : Module.Basis (Fin m) ℝ (Fin m → ℝ) := Pi.basisFun ℝ (Fin m)
  let b₂ : Module.Basis (Fin f) ℝ (Fin f → ℝ) := Pi.basisFun ℝ (Fin f)
  let b : Module.Basis (Fin m ⊕ Fin f) ℝ ((Fin m → ℝ) × (Fin f → ℝ)) := b₁.prod b₂
  let M₁ : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix b₁ b₁ A.toLinearMap
  let M₂ : Matrix (Fin f) (Fin f) ℝ := LinearMap.toMatrix b₂ b₂ D.toLinearMap
  let C : Matrix (Fin f) (Fin m) ℝ := fun i j => (L (b₁ j, 0)).2 i
  have hmat : LinearMap.toMatrix b b L.toLinearMap = Matrix.fromBlocks M₁ 0 C M₂ := by
    ext (i | i) (j | j)
    · simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₁, M₁, b,
        Module.Basis.prod_apply, Module.Basis.prod_repr_inl, ContinuousLinearMap.coe_coe,
        LinearMap.coe_inl, LinearMap.coe_inr, b₁, Pi.basisFun_repr]
      exact congrArg (fun v => v i) (hfst (Pi.basisFun ℝ (Fin m) j) 0)
    · simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, b,
        Module.Basis.prod_apply, Module.Basis.prod_repr_inl, ContinuousLinearMap.coe_coe,
        LinearMap.coe_inr, b₁, Pi.basisFun_repr]
      have := hfst 0 (b₂ j)
      simpa using congrArg (fun v => v i) this
    · simp only [LinearMap.toMatrix_apply, C, b, Module.Basis.prod_apply,
        Module.Basis.prod_repr_inr, ContinuousLinearMap.coe_coe, LinearMap.coe_inl, b₂,
        Pi.basisFun_repr]
      rfl
    · simp only [LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₂₂, M₂, b,
        Module.Basis.prod_apply, Module.Basis.prod_repr_inr, ContinuousLinearMap.coe_coe,
        LinearMap.coe_inr, b₂, Pi.basisFun_repr]
      exact congrArg (fun v => v i) (hsnd (Pi.basisFun ℝ (Fin f) j))
  rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix b₁, LinearMap.det_toMatrix b₂]

end OMA.P420860

open OMA.S_mo_420860 OMA.P420860 in
theorem OMA.solution : type_of% @OMA.S_mo_420860.main := by
  refine ⟨fun m f ψ g x y L A D hL hA hD => fibered_fderiv_det ψ g x y L A D hL hA hD, ?_⟩
  intro m f ι ψ g x y L A D hL hA hD
  have hdet : ∀ i, LinearMap.det (L i).toLinearMap =
      LinearMap.det (A i).toLinearMap * LinearMap.det (D i).toLinearMap :=
    fun i => fibered_fderiv_det (ψ i) (g i) (x i) (y i) (L i) (A i) (D i) (hL i) (hA i) (hD i)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hAp, hDp⟩ i
    rw [hdet i]
    exact mul_pos (hAp i) (hDp i)
  · rintro ⟨hAp, hLp⟩ i
    have hmul : 0 < LinearMap.det (A i).toLinearMap * LinearMap.det (D i).toLinearMap := by
      rw [← hdet i]; exact hLp i
    exact pos_of_mul_pos_right hmul (le_of_lt (hAp i))
  · rintro ⟨hLp, hDp⟩ i
    have hmul : 0 < LinearMap.det (A i).toLinearMap * LinearMap.det (D i).toLinearMap := by
      rw [← hdet i]; exact hLp i
    exact pos_of_mul_pos_left hmul (le_of_lt (hDp i))

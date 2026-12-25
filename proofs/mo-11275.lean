import OMAStatements.S_mo_11275
import Mathlib

open OMA.S_mo_11275

theorem OMA.solution : type_of% @OMA.S_mo_11275.main := by
  intro X Y _ _ _ _ R _ π
  let eAlg : Matrix Y Y R ≃ₐ[R] Module.End R (Y → R) :=
    { toFun := fun M => Matrix.mulVecLin M
      invFun := fun f y₁ y₂ => f (Pi.single y₂ 1) y₁
      left_inv := fun M => by
        ext y₁ y₂
        change (M.mulVec (Pi.single y₂ 1)) y₁ = M y₁ y₂
        simp [Matrix.mulVec_single]
      right_inv := fun f => by
        apply LinearMap.ext; intro v
        funext y₁
        have hv : v = ∑ y₂ : Y, v y₂ • Pi.single y₂ (1 : R) := by
          ext i; simp [Finset.sum_apply, Pi.single_apply]
        calc (Matrix.mulVecLin (fun a b => f (Pi.single b 1) a)) v y₁
            = ∑ y₂ : Y, f (Pi.single y₂ 1) y₁ * v y₂ := rfl
          _ = ∑ y₂ : Y, v y₂ * f (Pi.single y₂ 1) y₁ :=
                Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
          _ = (∑ y₂ : Y, v y₂ • f (Pi.single y₂ 1)) y₁ := by simp [Finset.sum_apply]
          _ = (∑ y₂ : Y, f (v y₂ • Pi.single y₂ (1 : R))) y₁ := by
                simp only [map_smul]
          _ = f (∑ y₂ : Y, v y₂ • Pi.single y₂ (1 : R)) y₁ := by
                rw [map_sum]
          _ = f v y₁ := by rw [← hv]
      map_mul' := fun M N => by
        apply LinearMap.ext; intro v
        exact (Matrix.mulVec_mulVec v M N).symm
      map_add' := fun M N => by
        apply LinearMap.ext; intro v
        exact Matrix.add_mulVec M N v
      commutes' := fun r => by
        apply LinearMap.ext; intro v
        funext y
        simp [Algebra.algebraMap_eq_smul_one] }
  refine ⟨⟨eAlg⟩, ?_, ?_, ?_⟩
  · intro M
    constructor
    · intro hM φ
      ext y₁ y₂
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases h : π y₁ = π y₂
      · change M y₁ y₂ * φ (π y₂) = φ (π y₁) * M y₁ y₂
        rw [h, mul_comm]
      · rw [hM y₁ y₂ h, zero_mul, mul_zero]
    · intro hcomm y₁ y₂ hne
      let φ : X → R := fun x => if x = π y₁ then 1 else 0
      have h := congrArg (fun A : Matrix Y Y R => A y₁ y₂) (hcomm φ)
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
      change M y₁ y₂ * (if π y₂ = π y₁ then (1 : R) else 0) =
        (if π y₁ = π y₁ then (1 : R) else 0) * M y₁ y₂ at h
      simp [hne.symm] at h
      exact h.symm
  · refine ⟨{
      toFun := fun M q => M.1 q.1.1 q.1.2
      invFun := fun f =>
        ⟨fun y₁ y₂ => if h : π y₁ = π y₂ then f ⟨(y₁, y₂), h⟩ else 0,
         fun y₁ y₂ hne => by simp [hne]⟩
      left_inv := fun ⟨M, hM⟩ => by
        apply Subtype.ext
        ext y₁ y₂
        by_cases h : π y₁ = π y₂
        · simp [h]
        · simp [h, hM y₁ y₂ h]
      right_inv := fun f => funext fun ⟨⟨y₁, y₂⟩, h⟩ => by simp [h]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }⟩
  · have hbij : Fintype.card {q : Y × Y // π q.1 = π q.2} =
        Fintype.card (Σ x : X, {y : Y // π y = x} × {y : Y // π y = x}) := by
      apply Fintype.card_congr
      exact
        { toFun := fun ⟨⟨y₁, y₂⟩, h⟩ => ⟨π y₁, (⟨y₁, rfl⟩, ⟨y₂, h.symm⟩)⟩
          invFun := fun ⟨x, (⟨y₁, h₁⟩, ⟨y₂, h₂⟩)⟩ => ⟨(y₁, y₂), h₁.trans h₂.symm⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, (⟨_, h₁⟩, ⟨_, _⟩)⟩ => by
            subst h₁; rfl }
    rw [hbij, Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro x _
    rw [Fintype.card_prod, sq]

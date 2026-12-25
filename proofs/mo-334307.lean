import OMAStatements.S_mo_334307
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_334307.main := by
  constructor
  · intro R _ A B C _ _ _ _ _ _ f g
    refine ⟨Algebra.TensorProduct.lift f g (fun a b ↦ Commute.all _ _), ⟨?_, ?_⟩, ?_⟩
    · intro a; simp
    · intro b; simp
    · intro h ⟨hf, hg⟩
      apply Algebra.TensorProduct.ext
      · ext a; simp [hf a]
      · ext b; simp [hg b]
  · rintro ⟨h, h0, h1⟩
    have hcomm_t : (TensorProduct.tmul ℚ (Polynomial.X : Polynomial ℚ) (1 : Polynomial ℚ)) *
        (TensorProduct.tmul ℚ (1 : Polynomial ℚ) (Polynomial.X : Polynomial ℚ)) =
        (TensorProduct.tmul ℚ (1 : Polynomial ℚ) (Polynomial.X : Polynomial ℚ)) *
        (TensorProduct.tmul ℚ (Polynomial.X : Polynomial ℚ) (1 : Polynomial ℚ)) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    have hcomm_f : FreeAlgebra.ι ℚ (0 : Fin 2) * FreeAlgebra.ι ℚ 1 =
        FreeAlgebra.ι ℚ 1 * FreeAlgebra.ι ℚ 0 := by
      have hm := congrArg h hcomm_t
      rw [map_mul, map_mul, h0, h1] at hm
      exact hm
    -- Test on upper-triangular / matrix representation in Matrix (Fin 2) (Fin 2) ℚ
    let E0 : Matrix (Fin 2) (Fin 2) ℚ := ![![0, 1], ![0, 0]]
    let E1 : Matrix (Fin 2) (Fin 2) ℚ := ![![1, 0], ![0, 0]]
    let φ : FreeAlgebra ℚ (Fin 2) →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
      FreeAlgebra.lift ℚ (fun i : Fin 2 ↦ if i = 0 then E0 else E1)
    have hmat := congrArg φ hcomm_f
    rw [map_mul, map_mul] at hmat
    simp only [φ, FreeAlgebra.lift_ι_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at hmat
    have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 1) hmat
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at hentry
    norm_num [E0, E1] at hentry

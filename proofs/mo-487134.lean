import OMAStatements.S_mo_487134
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.LinearAlgebra.Vandermonde

theorem OMA.solution : type_of% @OMA.S_mo_487134.main := by
  intro n
  constructor
  · intro p τ
    rw [map_sum]
    have hcomp : ∀ σ : Equiv.Perm (Fin n),
        MvPolynomial.rename τ (MvPolynomial.rename σ p) =
          MvPolynomial.rename (τ * σ) p := by
      intro σ
      rw [MvPolynomial.rename_rename]
      rfl
    simp_rw [hcomp]
    let eqv : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
      ⟨(τ * ·), (τ⁻¹ * ·), fun x => by simp, fun x => by simp⟩
    exact Equiv.sum_comp eqv (fun σ => MvPolynomial.rename σ p)
  · intro σ
    dsimp only
    let v : Fin n → MvPolynomial (Fin n) ℤ := MvPolynomial.X
    have hΔ : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i)) = (Matrix.vandermonde v).det :=
      (Matrix.det_vandermonde v).symm
    rw [hΔ]
    have hmap : MvPolynomial.rename σ (Matrix.vandermonde v).det =
        ((Matrix.vandermonde v).map (MvPolynomial.rename σ)).det :=
      RingHom.map_det (MvPolynomial.rename σ).toRingHom (Matrix.vandermonde v)
    rw [hmap]
    have hsub : (Matrix.vandermonde v).map (MvPolynomial.rename σ) =
        (Matrix.vandermonde v).submatrix σ id := by
      ext i j
      simp [Matrix.vandermonde, v, map_pow, MvPolynomial.rename_X]
    rw [hsub, Matrix.det_permute]

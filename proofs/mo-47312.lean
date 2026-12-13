import OMAStatements.S_mo_47312
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker

open Matrix
open scoped ComplexOrder

private lemma dotProduct_kronecker_tensor {n m : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (N : Matrix (Fin m) (Fin m) ℂ)
    (u : Fin n → ℂ) (v : Fin m → ℂ) :
    star (fun p : Fin n × Fin m => u p.1 * v p.2) ⬝ᵥ
      (Matrix.kroneckerMap (· * ·) M N *ᵥ (fun p : Fin n × Fin m => u p.1 * v p.2)) =
    (star u ⬝ᵥ (M *ᵥ u)) * (star v ⬝ᵥ (N *ᵥ v)) := by
  calc
    star (fun p : Fin n × Fin m => u p.1 * v p.2) ⬝ᵥ
        (Matrix.kroneckerMap (· * ·) M N *ᵥ (fun p : Fin n × Fin m => u p.1 * v p.2))
      = ∑ i : Fin n, ∑ j : Fin m, ∑ i' : Fin n, ∑ j' : Fin m,
          (star (u i) * (M i i' * u i')) * (star (v j) * (N j j' * v j')) := by
        simp only [dotProduct, mulVec, Pi.star_apply, star_mul', Matrix.kroneckerMap_apply,
          Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => by ring
    _ = ∑ i : Fin n, ∑ j : Fin m,
          (∑ i' : Fin n, star (u i) * (M i i' * u i')) *
          (∑ j' : Fin m, star (v j) * (N j j' * v j')) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul_sum]
    _ = (star u ⬝ᵥ (M *ᵥ u)) * (star v ⬝ᵥ (N *ᵥ v)) := by
        rw [← Finset.sum_mul_sum]
        simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]

theorem OMA.solution : type_of% @OMA.S_mo_47312.main := by
  intro n m hn _ A C hA hC hpos
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ hA.eigenvalues Finset.univ_nonempty
  set lam : ℝ := hA.eigenvalues i0
  refine ⟨A - (lam : ℂ) • 1, C + (lam : ℂ) • 1, ?_, ?_, ?_⟩
  · -- A' = A - lam • 1 is PosSemidef
    let U : Matrix (Fin n) (Fin n) ℂ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
    let D : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.diagonal (fun i : Fin n => ((hA.eigenvalues i - lam : ℝ) : ℂ))
    have hD : D.PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      have hle : lam ≤ hA.eigenvalues i := hi0 i (Finset.mem_univ i)
      exact_mod_cast sub_nonneg.mpr hle
    have hU : U * Uᴴ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2)
    have hspec : A = U * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using hA.spectral_theorem
    have heq : A - (lam : ℂ) • 1 = U * D * Uᴴ := by
      have hD_eq : D = Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) - (lam : ℂ) • 1 := by
        ext i j
        by_cases h : i = j <;> simp [D, h]
      rw [hD_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hU]
      exact congrArg (· - (lam : ℂ) • 1) hspec
    rw [heq]
    exact hD.mul_mul_conjTranspose_same U
  · -- C' = C + lam • 1 is PosSemidef
    have hC'_herm : (C + (lam : ℂ) • 1).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, hC.eq, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hC'_herm, fun v => ?_⟩
    let u : Fin n → ℂ := ⇑(hA.eigenvectorBasis i0)
    have hu_norm : star u ⬝ᵥ u = 1 := by
      have horth := hA.eigenvectorBasis.orthonormal.1 i0
      have hinner : @inner ℂ (EuclideanSpace ℂ (Fin n)) _ (hA.eigenvectorBasis i0) (hA.eigenvectorBasis i0) = 1 := by
        rw [inner_self_eq_norm_sq_to_K, horth]
        simp
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
      have hcomm : star u ⬝ᵥ u = u ⬝ᵥ star u := dotProduct_comm (star u) u
      simpa [u, hcomm] using hinner
    have hu_eig : A *ᵥ u = (lam : ℂ) • u := by
      simpa [u, lam] using hA.mulVec_eigenvectorBasis i0
    let w : Fin n × Fin m → ℂ := fun p => u p.1 * v p.2
    have hw := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpos).2 w
    rw [Matrix.add_mulVec, dotProduct_add] at hw
    have hcalc :
        star w ⬝ᵥ (Matrix.kroneckerMap (· * ·) A 1 *ᵥ w) +
          star w ⬝ᵥ (Matrix.kroneckerMap (· * ·) 1 C *ᵥ w) =
        star v ⬝ᵥ ((C + (lam : ℂ) • 1) *ᵥ v) := by
      rw [dotProduct_kronecker_tensor A 1 u v, dotProduct_kronecker_tensor 1 C u v,
        hu_eig, dotProduct_smul, Matrix.one_mulVec, Matrix.one_mulVec,
        Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul]
      simp only [hu_norm, smul_eq_mul, one_mul, mul_one, add_comm]
    rw [hcalc] at hw
    exact hw
  · -- A' ⊗ 1 + 1 ⊗ C' = A ⊗ 1 + 1 ⊗ C
    ext ⟨i1, j1⟩ ⟨i2, j2⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring

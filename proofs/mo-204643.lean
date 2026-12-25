import OMAStatements.S_mo_204643
import Mathlib

open OMA.S_mo_204643 Matrix

private lemma dot_J21_eq_Q21 (v : Fin 3 → ℂ) :
    dotProduct (star v) (J21.mulVec v) = ((Q21 v : ℝ) : ℂ) := by
  have h1 : ∀ c : ℂ, star c * c = ((‖c‖ : ℝ) : ℂ) ^ 2 := fun c => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, J21, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Pi.star_apply, Q21]
  push_cast
  rw [← h1 (v 0), ← h1 (v 1), ← h1 (v 2)]
  ring

private lemma Q21_mulVec_of_U21 (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : IsInU21 A)
    (v : Fin 3 → ℂ) : Q21 (A.mulVec v) = Q21 v := by
  have hC : ((Q21 (A.mulVec v) : ℝ) : ℂ) = ((Q21 v : ℝ) : ℂ) := by
    rw [← dot_J21_eq_Q21 (A.mulVec v), ← dot_J21_eq_Q21 v]
    calc dotProduct (star (A.mulVec v)) (J21.mulVec (A.mulVec v))
        = dotProduct (star v ᵥ* Aᴴ) ((J21 * A).mulVec v) := by
          rw [Matrix.star_mulVec, Matrix.mulVec_mulVec]
      _ = dotProduct (star v) (Aᴴ.mulVec ((J21 * A).mulVec v)) := by
          exact (Matrix.dotProduct_mulVec (star v) Aᴴ ((J21 * A).mulVec v)).symm
      _ = dotProduct (star v) ((Aᴴ * J21 * A).mulVec v) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct (star v) (J21.mulVec v) := by rw [hA]
  exact Complex.ofReal_injective hC

theorem OMA.solution : type_of% @OMA.S_mo_204643.main := by
  refine ⟨?_, Q21_mulVec_of_U21, ?_, by norm_num⟩
  · have hmul : ∀ A B : Matrix (Fin 3) (Fin 3) ℂ, IsInU21 A → IsInU21 B → IsInU21 (A * B) :=
      fun A B hA hB => by
        unfold IsInU21 at hA hB ⊢
        calc (A * B)ᴴ * J21 * (A * B)
            = Bᴴ * (Aᴴ * J21 * A) * B := by
              rw [Matrix.conjTranspose_mul]
              simp only [Matrix.mul_assoc]
          _ = Bᴴ * J21 * B := by rw [hA]
          _ = J21 := hB
    refine ⟨⟨by simp [IsInU21], Matrix.det_one⟩, hmul,
      fun A B hA hB => ⟨hmul A B hA.1 hB.1, by rw [Matrix.det_mul, hA.2, hB.2, mul_one]⟩, ?_⟩
    intro A hA
    have hdet := congrArg Matrix.det hA
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose] at hdet
    have hJdet : J21.det = -1 := by
      simp [J21, Matrix.det_fin_three]
    rw [hJdet] at hdet
    have hnorm : star A.det * A.det = 1 := by linear_combination -hdet
    have hsq : ((‖A.det‖ ^ 2 : ℝ) : ℂ) = (1 : ℂ) := by
      rw [← hnorm, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hsqR : ‖A.det‖ ^ 2 = 1 := by exact_mod_cast hsq
    nlinarith [norm_nonneg A.det]
  · intro A hA z hz
    dsimp only
    have hQ : Q21 (A.mulVec ![z 0, z 1, 1]) = Q21 ![z 0, z 1, 1] := Q21_mulVec_of_U21 A hA _
    have hneg : Q21 ![z 0, z 1, 1] < 0 := by
      simp only [Q21, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, norm_one, one_pow]
      linarith
    rw [← hQ] at hneg
    have hlt : ‖(A.mulVec ![z 0, z 1, 1]) 0‖ ^ 2 + ‖(A.mulVec ![z 0, z 1, 1]) 1‖ ^ 2 <
        ‖(A.mulVec ![z 0, z 1, 1]) 2‖ ^ 2 := by
      unfold Q21 at hneg; linarith
    have hw2_ne : (A.mulVec ![z 0, z 1, 1]) 2 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hlt
      nlinarith [sq_nonneg ‖(A.mulVec ![z 0, z 1, 1]) 0‖, sq_nonneg ‖(A.mulVec ![z 0, z 1, 1]) 1‖]
    have hpos : 0 < ‖(A.mulVec ![z 0, z 1, 1]) 2‖ ^ 2 := by
      exact sq_pos_of_pos (norm_pos_iff.mpr hw2_ne)
    refine ⟨hw2_ne, ?_⟩
    simp only [norm_div, div_pow]
    rw [← add_div, div_lt_one hpos]
    exact hlt

import OMAStatements.S_mo_458650
import Mathlib.Algebra.BigOperators.Fin

open OMA.S_mo_458650

private lemma padMatrix_mul {R : Type} [CommRing R] {k : ℕ}
    (A B : Matrix (Fin k) (Fin k) R) :
    padMatrix (A * B) = padMatrix A * padMatrix B := by
  ext i j
  simp only [padMatrix, Matrix.mul_apply, Fin.sum_univ_castSucc]
  by_cases hi : i.val < k
  · by_cases hj : j.val < k
    · simp [hi, hj]
    · simp [hi, hj]
  · simp [hi]

theorem OMA.solution : type_of% @OMA.S_mo_458650.main := by
  intro R _ k
  let ι : Matrix (Fin k) (Fin k) R →ₗ[R] Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    { toFun := padMatrix
      map_add' := fun A B => by
        ext i j; simp only [padMatrix, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun r A => by
        ext i j; simp only [padMatrix, Matrix.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  refine ⟨ι, fun _ => rfl, ?_, ?_⟩
  · intro A B
    change padMatrix (A * B - B * A) = padMatrix A * padMatrix B - padMatrix B * padMatrix A
    rw [← padMatrix_mul, ← padMatrix_mul]
    ext i j; simp only [padMatrix, Matrix.sub_apply]; split_ifs <;> simp
  · intro A B hAB
    ext i j
    have h := congrFun (congrFun hAB i.castSucc) j.castSucc
    simpa [ι, padMatrix] using h

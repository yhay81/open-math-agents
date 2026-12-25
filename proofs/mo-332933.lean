import OMAStatements.S_mo_332933
import Mathlib

open OMA.S_mo_332933

private lemma gaugeAct_operMat {R : Type} [CommRing R] (D : Derivation ℤ R R) (w q : R) :
    gaugeAct D w (operMat q) = !![-w, 1; q - w ^ 2 - D w, w] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gaugeAct, unip, operMat, unipInv, matDeriv, Matrix.mul_apply, Fin.sum_univ_two,
      Derivation.map_one_eq_zero] <;>
    ring

theorem OMA.solution : type_of% @OMA.S_mo_332933.main := by
  intro R _ D
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q
    simp [operMat, Matrix.trace, Matrix.diag]
  · intro q u v
    constructor
    · rintro ⟨h1, h2⟩
      have hv : v = D u := (sub_eq_zero.mp h1).symm
      exact ⟨hv, by simpa [hv] using h2⟩
    · rintro ⟨rfl, h2⟩
      exact ⟨sub_self _, h2⟩
  · intro q w
    rw [gaugeAct_operMat, map_neg]
    constructor
    · intro h
      have h10 := congr_fun (congr_fun h 1) 0
      simp only [borelMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val'] at h10
      linear_combination h10
    · intro hq
      ext i j
      fin_cases i <;> fin_cases j <;> simp [borelMat]
      · linear_combination hq
  · intro q₁ q₂ t h
    rw [gaugeAct_operMat] at h
    have h11 := congr_fun (congr_fun h 1) 1
    simp only [operMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val'] at h11
    have h10 := congr_fun (congr_fun h 1) 0
    simp only [operMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val'] at h10
    refine ⟨h11, ?_⟩
    rw [h11, map_zero] at h10
    simpa using h10

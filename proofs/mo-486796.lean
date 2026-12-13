import OMAStatements.S_mo_486796
import Mathlib.Tactic.Linarith

theorem OMA.solution : type_of% @OMA.S_mo_486796.main := by
  open Matrix in
  intro n P A H hP2 hPherm h1PA hAP
  have hPA : P * A = A := by
    have hsub : A - P * A = 0 := by
      simpa [sub_mul, one_mul] using h1PA
    exact (sub_eq_zero.mp hsub).symm
  have hAstarP : Aᴴ * P = Aᴴ := by
    have h := congr_arg Matrix.conjTranspose hPA
    rw [Matrix.conjTranspose_mul, hPherm] at h
    exact h
  have hPAAstarP : P * (A * Aᴴ) * P = A * Aᴴ := by
    calc
      P * (A * Aᴴ) * P = (P * A) * (Aᴴ * P) := by simp [Matrix.mul_assoc]
      _ = A * Aᴴ := by rw [hPA, hAstarP]
  have htr_PHP : Matrix.trace (P * H * P) = Matrix.trace (P * H) := by
    rw [Matrix.trace_mul_comm (P * H) P, ← Matrix.mul_assoc, hP2]
  have htr_AAstar : Matrix.trace (A * Aᴴ) = ∑ i : Fin n, ∑ j : Fin n, ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have htr_eq : Matrix.trace (P * H * P - A * Aᴴ) =
      Matrix.trace (P * H) - ∑ i : Fin n, ∑ j : Fin n, ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace_sub, htr_PHP, htr_AAstar]
  have hre_eq : (Matrix.trace (P * H * P - A * Aᴴ)).re =
      (Matrix.trace (P * H)).re - ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
    rw [htr_eq, Complex.sub_re, Complex.re_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact Complex.ofReal_re _
  have hre_le : (Matrix.trace (P * H * P - A * Aᴴ)).re ≤ (Matrix.trace (P * H)).re := by
    have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
    linarith
  exact ⟨hPA, hPAAstarP, htr_eq, hre_eq, hre_le⟩

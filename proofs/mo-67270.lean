import OMAStatements.S_mo_67270
import Mathlib

private def sigma : Fin 4 × Fin 2 → Fin 4 × Fin 2
  | (0, 0) => (1, 0)
  | (0, 1) => (2, 1)
  | (1, 0) => (0, 0)
  | (1, 1) => (3, 1)
  | (2, 0) => (3, 0)
  | (2, 1) => (0, 1)
  | (3, 0) => (2, 0)
  | (3, 1) => (1, 1)

private def matA : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℚ :=
  fun p q => if q = sigma p then 1 else 0

theorem OMA.solution : type_of% @OMA.S_mo_67270.main := by
  refine ⟨matA, matA, ?_, ?_, ?_⟩
  · intro i r s
    fin_cases i <;> fin_cases r <;> fin_cases s <;> simp [matA, sigma]
  · intro i j
    change Matrix.det (Matrix.of fun r s : Fin 2 => matA (i, r) (j, s)) = 0
    rw [Matrix.det_fin_two]
    fin_cases i <;> fin_cases j <;> simp [matA, sigma]
  · ext p q
    have hinv : ∀ x : Fin 4 × Fin 2, sigma (sigma x) = x := by decide
    have hmul : (matA * matA) p q = if q = sigma (sigma p) then 1 else 0 := by
      simp only [Matrix.mul_apply, matA]
      rw [Finset.sum_eq_single (sigma p)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmul, hinv p, Matrix.one_apply]
    by_cases h1 : q = p
    · subst h1; simp
    · simp [h1, Ne.symm h1]

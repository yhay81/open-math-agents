import OMAStatements.S_mo_400614

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_400614.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) sym2Mat is a monoid hom with trace tr^2 - det and det det^3
    intro K _ A B
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_400614.sym2Mat]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [OMA.S_mo_400614.sym2Mat, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring
    · simp [OMA.S_mo_400614.sym2Mat, Matrix.trace_fin_two, Matrix.trace_fin_three, Matrix.det_fin_two]
      ring
    · simp [OMA.S_mo_400614.sym2Mat, Matrix.det_fin_two, Matrix.det_fin_three]
      ring
  · -- (2) Self-duality of sym2Form
    intro K _ A
    refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_400614.sym2Form]
    · simp [OMA.S_mo_400614.sym2Form, Matrix.det_fin_three]; ring
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [OMA.S_mo_400614.sym2Mat, OMA.S_mo_400614.sym2Form, Matrix.mul_apply,
          Fin.sum_univ_three, Matrix.det_fin_two] <;> ring
  · -- (3) Clebsch-Gordan character identity
    intro K _ α hα
    simp only [OMA.S_mo_400614.chi2, OMA.S_mo_400614.chi4]
    field_simp [hα]
    ring
  · -- (4) Local Euler factor factorization
    intro K _ α X hα
    field_simp [hα]
  · -- (5) Ramification separation
    intro G K V W _ _ _ _ _ _ ρ σ τ ⟨v, hv⟩ hW ⟨e, he⟩
    apply hv
    apply e.injective
    rw [he τ v, hW (e v)]

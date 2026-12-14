import OMAStatements.S_mo_368266
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic

theorem OMA.solution : type_of% @OMA.S_mo_368266.main := by
  intro n g
  have h1 : g.1 * g.1.conjTranspose = 1 := Matrix.mem_unitaryGroup_iff.mp g.2
  have h2 : g.1.conjTranspose * g.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp g.2
  refine ⟨h1, h2, ⟨⟨g.1, g.1.conjTranspose, h1, h2⟩, rfl⟩, ?_⟩
  have hdet : g.1.det * star g.1.det = 1 := by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, h1, Matrix.det_one]
  have hns : (Complex.normSq g.1.det : ℂ) = 1 := by
    rw [← Complex.mul_conj]
    exact hdet
  have hnsR : Complex.normSq g.1.det = 1 := Complex.ofReal_inj.mp (by simpa using hns)
  have hsq : ‖g.1.det‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, hnsR]
  have hnonneg : 0 ≤ ‖g.1.det‖ := norm_nonneg _
  nlinarith

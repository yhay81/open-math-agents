import OMAStatements.S_mo_330509
import Mathlib

open OMA.S_mo_330509

theorem OMA.solution : type_of% @OMA.S_mo_330509.main := by
  classical
  intro n G hdeg
  have hsum := G.sum_degrees_eq_twice_card_edges
  have h1 : ∀ v : Fin n, G.degree v = 1 := fun v => by
    simpa [vertexDegree] using hdeg v
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  simpa [edgeCount] using hsum.symm

import OMAStatements.S_mo_307567
import Mathlib

open OMA.S_mo_307567 in
theorem OMA.solution : type_of% @OMA.S_mo_307567.main := by
  intro ε a b c hε0 hε1 hc h1 h2 h3
  have hadd : (1 + ε) * (a + b) + 2 * c ≤ 2 := by linarith
  have hpos : 0 < a + b := by
    have h4 : 1 ≤ 2 * ε * (a + b) := by linarith
    nlinarith
  nlinarith

import OMAStatements.S_mo_429378
import Mathlib

/-! Proof of mo-429378: Roth's theorem, Mathlib's `roth_3ap_theorem_nat` with `N = cornersTheoremBound (ε / 3)`. -/

theorem OMA.solution : type_of% @OMA.S_mo_429378.main := by
  intro ε hε
  refine ⟨cornersTheoremBound (ε / 3), fun n hn A hA hAε => ?_⟩
  exact roth_3ap_theorem_nat ε hε hn A hA hAε

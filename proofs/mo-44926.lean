import OMAStatements.S_mo_44926
import Mathlib

/-!
Proof for MathOverflow 44926: taking determinants in `A * Aᴴ = n • 1` gives
`det A * star (det A) = n ^ n` (Mathlib's `Matrix.IsHadamard.det_mul_star_det`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_44926.main := by
  intro n A hA
  simpa using hA.det_mul_star_det

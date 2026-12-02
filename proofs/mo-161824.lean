import OMAStatements.S_mo_161824
import Mathlib

/-!
Proof for MathOverflow 161824: the classical argument comparing three `±1` rows (Mathlib's
`Matrix.IsHadamard.four_dvd_card`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_161824.main := by
  intro n A hA hn
  simpa using hA.four_dvd_card (by simpa using hn)

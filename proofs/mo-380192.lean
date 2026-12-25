import OMAStatements.S_mo_380192
import Mathlib

open OMA.S_mo_380192 in
theorem OMA.solution : type_of% @OMA.S_mo_380192.main := by
  intro a k j hj
  have hdvd : j.factorial ∣ k.factorial := Nat.factorial_dvd_factorial hj
  rcases hdvd with ⟨q, hq⟩
  refine ⟨(q : ℤ) * a ^ j, ?_⟩
  have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [hq]
  push_cast
  field_simp [hj0]

import OMAStatements.S_mo_188699
import Mathlib

open OMA.S_mo_188699 in
theorem OMA.solution : type_of% @OMA.S_mo_188699.main := by
  intro G _ f hsurj
  obtain ⟨a, ha⟩ := hsurj (Equiv.swap 0 1)
  obtain ⟨b, hb⟩ := hsurj (Equiv.swap 1 2)
  have hcomm : f (a * b) = f (b * a) := by rw [mul_comm]
  rw [map_mul, map_mul, ha, hb] at hcomm
  have hval := congr_arg (fun σ : Equiv.Perm (Fin 3) => σ 0) hcomm
  simp [Equiv.Perm.mul_apply] at hval
  exact absurd hval (by decide)

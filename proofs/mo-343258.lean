import OMAStatements.S_mo_343258
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_343258.main := by
  intro p h m n hp
  have hp_pos : 0 < p := hp.pos
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, mul_comm]
  · rw [← pow_add, mul_add]
  · intro k
    have heq : (p ^ m : ZMod (p ^ (m + n))) * (k : ZMod (p ^ (m + n))) =
        ((p ^ m * k : ℕ) : ZMod (p ^ (m + n))) := by push_cast; rfl
    rw [heq, ZMod.natCast_eq_zero_iff, pow_add]
    exact Nat.mul_dvd_mul_iff_left (pow_pos hp_pos m)

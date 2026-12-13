import OMAStatements.S_mo_497319

namespace MO497319Proof

open Cardinal

private theorem main_proof :
    ∀ a : Cardinal.{0},
      (a + a = a ↔ a = 0 ∨ ℵ₀ ≤ a) ∧
      ((2 : Cardinal.{0}) ^ a = a ^ a ↔ a = 0 ∨ a = 2 ∨ ℵ₀ ≤ a) := by
  intro a
  constructor
  · constructor
    · intro h
      by_cases hinf : ℵ₀ ≤ a
      · exact Or.inr hinf
      · left
        have hlt : a < ℵ₀ := lt_of_not_ge hinf
        obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp hlt
        have hnat : n + n = n := by
          have hcast : ((n + n : ℕ) : Cardinal.{0}) = (n : Cardinal.{0}) := by
            simpa only [Nat.cast_add] using h
          exact Nat.cast_injective hcast
        have hn0 : n = 0 := by omega
        rw [hn0, Nat.cast_zero]
    · rintro (rfl | hinf)
      · exact add_zero 0
      · exact Cardinal.add_eq_self hinf
  · constructor
    · intro h
      by_cases hinf : ℵ₀ ≤ a
      · exact Or.inr (Or.inr hinf)
      · have hlt : a < ℵ₀ := lt_of_not_ge hinf
        obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp hlt
        have hnat : 2 ^ n = n ^ n := by
          have hcast : ((2 ^ n : ℕ) : Cardinal.{0}) = ((n ^ n : ℕ) : Cardinal.{0}) := by
            rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← Cardinal.power_natCast,
              ← Cardinal.power_natCast]
            exact h
          exact Nat.cast_injective hcast
        match n with
        | 0 => exact Or.inl (Nat.cast_zero)
        | 1 => simp at hnat
        | 2 => exact Or.inr (Or.inl (Nat.cast_ofNat))
        | k + 3 =>
          exfalso
          have hlt_pow : 2 ^ (k + 3) < (k + 3) ^ (k + 3) :=
            Nat.pow_lt_pow_left (by omega) (by omega)
          omega
    · rintro (rfl | rfl | hinf)
      · simp
      · rfl
      · exact (Cardinal.power_self_eq hinf).symm

end MO497319Proof

theorem OMA.solution : type_of% @OMA.S_mo_497319.main := MO497319Proof.main_proof

import OMAStatements.S_mo_432722

/-!
Proof for MathOverflow 432722: direct verification that `σ = (0 1)(2 3)` in `Equiv.Perm (Fin 4)`
has order 2, sign 1, and generates a cyclic subgroup of cardinality 2.
Credit: @yhay81
-/

open OMA.S_mo_432722

theorem OMA.solution : type_of% @OMA.S_mo_432722.main := by
  have hne : doubleTransposition ≠ 1 := by
    intro h
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 4) => σ 0) h
    revert h0
    decide
  have hsq : doubleTransposition * doubleTransposition = 1 :=
    Equiv.ext (by decide)
  have hord : orderOf doubleTransposition = 2 := by
    rw [orderOf_eq_prime (p := 2) (by rw [sq, hsq]) hne]
  have hsign : Equiv.Perm.sign doubleTransposition = 1 := by
    simp [doubleTransposition, Equiv.Perm.sign_swap]
  have hcard : Nat.card (Subgroup.zpowers doubleTransposition) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_zpowers, hord]
  exact ⟨hne, hsq, hord, hsign, hcard⟩

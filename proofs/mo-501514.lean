import OMAStatements.S_mo_501514
import Mathlib

open OMA.S_mo_501514

theorem OMA.solution : type_of% @OMA.S_mo_501514.main := by
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · intro k hk
    interval_cases k <;> rfl
  · intro G _ hcard
    exact Nat.card_eq_one_iff_unique.mp hcard |>.1
  · intro S r
    constructor
    · rintro ⟨e⟩
      have hne : Nonempty S := by
        obtain ⟨s⟩ := Quotient.exists_rep (e.symm ())
        exact ⟨s⟩
      refine ⟨hne, fun x y => ?_⟩
      have hq : (Quotient.mk r x : Quotient r) = Quotient.mk r y :=
        e.injective (Subsingleton.elim _ _)
      exact Quotient.exact hq
    · rintro ⟨⟨s₀⟩, hall⟩
      refine ⟨{
        toFun := fun _ => ()
        invFun := fun _ => Quotient.mk r s₀
        left_inv := fun q => by
          induction q using Quotient.inductionOn with
          | h s => exact Quotient.sound (hall s₀ s)
        right_inv := fun u => by cases u; rfl
      }⟩
  · intro S r₁ r₂ hle huniq
    have hiff : ∀ r : Setoid S, Nonempty (Quotient r ≃ Unit) ↔ Nonempty S ∧ ∀ x y : S, r.r x y := by
      intro r
      constructor
      · rintro ⟨e⟩
        obtain ⟨s⟩ := Quotient.exists_rep (e.symm ())
        exact ⟨⟨s⟩, fun x y => Quotient.exact (e.injective (Subsingleton.elim _ _))⟩
      · rintro ⟨⟨s₀⟩, hall⟩
        exact ⟨⟨fun _ => (), fun _ => Quotient.mk r s₀,
          fun q => Quotient.inductionOn q fun s => Quotient.sound (hall s₀ s),
          fun u => by cases u; rfl⟩⟩
    obtain ⟨hne, hall⟩ := (hiff r₁).mp huniq
    exact (hiff r₂).mpr ⟨hne, fun x y => hle x y (hall x y)⟩

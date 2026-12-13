import OMAStatements.S_mo_506997
import Mathlib.Data.ZMod.Basic

private def sdpEquiv {N G : Type*} [Group N] [Group G] (φ : G →* MulAut N) :
    SemidirectProduct N G φ ≃ N × G where
  toFun x := (x.left, x.right)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma card_sdp {N G : Type*} [Group N] [Group G] (φ : G →* MulAut N) :
    Nat.card (SemidirectProduct N G φ) = Nat.card N * Nat.card G := by
  rw [Nat.card_congr (sdpEquiv φ), Nat.card_prod]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506997.main) := by
  rintro ⟨φ₁, φ₂, hcard⟩
  rw [card_sdp φ₂, card_sdp φ₁] at hcard
  have h2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card 2]
  have hA5 : Nat.card (alternatingGroup (Fin 5)) ≤ 120 := by
    calc
      Nat.card (alternatingGroup (Fin 5))
          ≤ Nat.card (Equiv.Perm (Fin 5)) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = 120 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
        decide
  rw [h2] at hcard
  omega

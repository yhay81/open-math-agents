import OMAStatements.S_mo_185441
import Mathlib

namespace OMA.P_mo_185441

open OMA.S_mo_185441 CategoryTheory

end OMA.P_mo_185441

open OMA.P_mo_185441 OMA.S_mo_185441 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_185441.main := by
  intro G H _ _ φ N _ α op₁ op₂ e a b c
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨{
      toFun := fun f => f.hom
      invFun := fun g => {
        hom := g
        inv := g⁻¹
        hom_inv_id := inv_mul_cancel g
        inv_hom_id := mul_inv_cancel g }
      left_inv := fun f => by ext; rfl
      right_inv := fun g => rfl
      map_mul' := fun f₁ f₂ => rfl }⟩
  · intro x y
    exact ⟨Iso.refl _⟩
  · intro hu1 hu2 hint
    have heq : ∀ x y : α, op₁ x y = op₂ x y := fun x y => by
      have h := hint x e e y
      rw [(hu1 x).2, (hu1 y).1, (hu2 x).2, (hu2 y).1] at h
      exact h.symm
    have hcomm : ∀ x y : α, op₁ x y = op₁ y x := fun x y => by
      have h := hint e x y e
      rw [(hu1 x).1, (hu1 y).2, (hu2 y).1, (hu2 x).2] at h
      exact (heq x y).trans h
    refine ⟨heq a b, hcomm a b, ?_⟩
    have h := hint a b e c
    rw [(hu1 c).1, (hu2 a).2, ← heq (op₁ a b) c, ← heq b c] at h
    exact h
  · have hq : Nonempty (G ⧸ φ.ker ≃* φ.range) := ⟨QuotientGroup.quotientKerEquivRange φ⟩
    rcases hq with ⟨eqv⟩
    calc Nat.card G
        = Nat.card (G ⧸ φ.ker) * Nat.card φ.ker := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
      _ = Nat.card φ.ker * Nat.card (G ⧸ φ.ker) := mul_comm _ _
      _ = Nat.card φ.ker * Nat.card φ.range := by rw [Nat.card_congr eqv.toEquiv]
  · rw [mul_comm]
    exact Subgroup.card_eq_card_quotient_mul_card_subgroup N

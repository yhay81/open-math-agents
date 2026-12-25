import OMAStatements.S_mo_179424
import Mathlib

open OMA.S_mo_179424 in
theorem OMA.solution : type_of% @OMA.S_mo_179424.main := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold points
    rw [Finset.card_image_of_injOn (fun x _ y _ h => (Prod.mk.inj h).1), Finset.card_range]
  · intro z hz
    unfold points at hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    exact ⟨Finset.mem_range.mp hx, Nat.mod_lt _ hp.pos⟩
  · intro a ha b hb c hc hab hbc hca hzero
    unfold points at ha hb hc
    rcases Finset.mem_image.mp ha with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨x₂, hx₂, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨x₃, hx₃, rfl⟩
    have hx₁p : x₁ < p := Finset.mem_range.mp hx₁
    have hx₂p : x₂ < p := Finset.mem_range.mp hx₂
    have hx₃p : x₃ < p := Finset.mem_range.mp hx₃
    have h12 : x₁ ≠ x₂ := fun h => hab (by subst h; rfl)
    have h23 : x₂ ≠ x₃ := fun h => hbc (by subst h; rfl)
    have h31 : x₃ ≠ x₁ := fun h => hca (by subst h; rfl)
    have hzmod := congr_arg (Int.castRingHom (ZMod p)) hzero
    simp only [map_add, map_sub, map_mul, map_zero, map_natCast, ZMod.natCast_mod, Nat.cast_pow] at hzmod
    have hfac : -(((x₁ : ZMod p) - x₂) * ((x₂ : ZMod p) - x₃) * ((x₃ : ZMod p) - x₁)) = 0 := by
      linear_combination -hzmod
    rw [neg_eq_zero] at hfac
    have hne : ∀ u v : ℕ, u < p → v < p → u ≠ v → (u : ZMod p) - (v : ZMod p) ≠ 0 := by
      intro u v hu hv huv h0
      have heq : (u : ZMod p) = (v : ZMod p) := sub_eq_zero.mp h0
      have hval := congr_arg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hu, ZMod.val_natCast_of_lt hv] at hval
      exact huv hval
    exact mul_ne_zero (mul_ne_zero (hne x₁ x₂ hx₁p hx₂p h12) (hne x₂ x₃ hx₂p hx₃p h23))
      (hne x₃ x₁ hx₃p hx₁p h31) hfac

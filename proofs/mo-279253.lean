import OMAStatements.S_mo_279253
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators

open OMA.S_mo_279253

theorem OMA.solution : type_of% @OMA.S_mo_279253.main := by
  intro k R G _ _ _ _ _ _ _ hcard
  let ρ : R → R := fun x => (Fintype.card G : k)⁻¹ • ∑ g : G, g • x
  refine ⟨ρ, ?_, ?_, ?_, ?_⟩
  · intro x h
    dsimp only [ρ]
    rw [smul_comm, Finset.smul_sum]
    congr 1
    have hmul : ∀ g : G, h • (g • x) = (h * g) • x := fun g => (mul_smul h g x).symm
    simp_rw [hmul]
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun _ => rfl
  · intro a ha
    dsimp only [ρ]
    simp_rw [ha]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
        smul_smul, inv_mul_cancel₀ hcard, one_smul]
  · intro x y
    dsimp only [ρ]
    simp_rw [smul_add]
    rw [Finset.sum_add_distrib, smul_add]
  · intro a x ha
    dsimp only [ρ]
    have hmul : ∀ g : G, g • (a * x) = a * (g • x) := fun g => by
      rw [smul_mul', ha g]
    simp_rw [hmul]
    rw [← Finset.mul_sum, mul_smul_comm]

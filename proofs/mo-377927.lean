import OMAStatements.S_mo_377927
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_377927.main := by
  intro Ω A _ _ σ cp2 hcp2
  have hgen : ∀ M : Ω, M = (σ M) • cp2 := by
    intro M
    apply σ.injective
    rw [map_zsmul, hcp2, zsmul_eq_mul, mul_one]; simp
  have hform : ∀ (Z : Multiplicative Ω →* A) (M : Ω),
      Z (Multiplicative.ofAdd M) = (Z (Multiplicative.ofAdd cp2)) ^ (σ M) := by
    intro Z M
    have hM := hgen M
    calc Z (Multiplicative.ofAdd M)
        = Z (Multiplicative.ofAdd ((σ M) • cp2)) := by rw [← hM]
      _ = Z ((Multiplicative.ofAdd cp2) ^ (σ M)) := rfl
      _ = (Z (Multiplicative.ofAdd cp2)) ^ (σ M) := map_zpow Z _ _
  refine ⟨hform, ?_, ?_, ?_⟩
  · intro Z₁ Z₂
    constructor
    · intro h; rw [h]
    · intro h
      ext x
      change Z₁ (Multiplicative.ofAdd (Multiplicative.toAdd x)) =
        Z₂ (Multiplicative.ofAdd (Multiplicative.toAdd x))
      rw [hform Z₁, hform Z₂, h]
  · intro Z M₁ M₂
    exact ⟨map_mul Z (Multiplicative.ofAdd M₁) (Multiplicative.ofAdd M₂),
      map_inv Z (Multiplicative.ofAdd M₁)⟩
  · refine ⟨{
      toFun := fun Z ↦ Z (Multiplicative.ofAdd cp2)
      invFun := fun a ↦ {
        toFun := fun x ↦ a ^ (σ (Multiplicative.toAdd x))
        map_one' := by simp
        map_mul' := fun x y ↦ by
          change a ^ (σ (Multiplicative.toAdd x + Multiplicative.toAdd y)) = _
          rw [map_add, zpow_add] }
      left_inv := fun Z ↦ by
        ext x
        change (Z (Multiplicative.ofAdd cp2)) ^ (σ (Multiplicative.toAdd x)) =
          Z (Multiplicative.ofAdd (Multiplicative.toAdd x))
        exact (hform Z _).symm
      right_inv := fun a ↦ by
        change a ^ (σ cp2) = a
        rw [hcp2, zpow_one]
      map_mul' := fun Z₁ Z₂ ↦ rfl }⟩

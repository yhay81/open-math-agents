import OMAStatements.S_mo_92495
import Mathlib

namespace MO92495

open OMA.S_mo_92495

private lemma unit_mul_mem_iff {K : Type} [CommRing K] (R : Subring K) (u : (↥R)ˣ) (x : K) :
    ((u : ↥R) : K) * x ∈ R ↔ x ∈ R := by
  constructor
  · intro hx
    have h := R.mul_mem ((u⁻¹ : (↥R)ˣ) : ↥R).2 hx
    have heq : ((((u⁻¹ : (↥R)ˣ) : ↥R) : K) * (((u : ↥R) : K) * x)) = x := by
      rw [← mul_assoc]
      have hu : (((u⁻¹ : (↥R)ˣ) : ↥R) : K) * ((u : ↥R) : K) = 1 := by
        exact_mod_cast (Units.inv_mul u)
      rw [hu, one_mul]
    rwa [heq] at h
  · intro hx
    exact R.mul_mem (u : ↥R).2 hx

private lemma main_proof :
    ∀ (K V : Type) [CommRing K] [AddCommGroup V] [Module K V] (R : Subring K)
      (ψ : V →ₗ[K] V →ₗ[K] K) (L : AddSubgroup V) (γ : V ≃ₗ[K] V) (f : Kˣ) (u : (↥R)ˣ),
      (∀ x y, ψ (γ x) (γ y) = (f : K) * ((u : ↥R) : K) * ψ x y) →
      (∀ x ∈ L, ∀ y ∈ L, ψ x y ∈ R) →
      (∀ x ∈ img γ L, scaled f ψ x ∈ dualLat R (img γ L)) ∧
      (∀ x y, scaled f ψ (γ x) (γ y) = ((u : ↥R) : K) * ψ x y) ∧
      dualFor R (scaled f ψ) (img γ L) = img γ (dualFor R ψ L) ∧
      (img γ L).relIndex (dualFor R (scaled f ψ) (img γ L)) = L.relIndex (dualFor R ψ L) ∧
      (dualFor R ψ L = L → dualFor R (scaled f ψ) (img γ L) = img γ L) ∧
      (∀ (m : ℕ) (x : V), x ∈ dualFor R ((m : K) • scaled f ψ) (img γ L) ↔
        m • x ∈ dualFor R (scaled f ψ) (img γ L)) ∧
      (∀ m : ℕ, L ≤ img γ L → (∀ x ∈ img γ L, m • x ∈ L) →
        dualLat R (img γ L) ≤ dualLat R L ∧ ∀ φ ∈ dualLat R L, m • φ ∈ dualLat R (img γ L)) := by
  intro K V _ _ _ R ψ L γ f u hγ hL
  have h2 : ∀ x y, scaled f ψ (γ x) (γ y) = ((u : ↥R) : K) * ψ x y := by
    intro x y
    change (↑f⁻¹ : K) * ψ (γ x) (γ y) = ((u : ↥R) : K) * ψ x y
    rw [hγ x y, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
  have h1 : ∀ x ∈ img γ L, scaled f ψ x ∈ dualLat R (img γ L) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    change scaled f ψ (γ x) (γ y) ∈ R
    rw [h2 x y]
    exact (unit_mul_mem_iff R u _).mpr (hL x hx y hy)
  have h3 : dualFor R (scaled f ψ) (img γ L) = img γ (dualFor R ψ L) := by
    ext z
    constructor
    · intro hz
      refine ⟨γ.symm z, ?_, γ.apply_symm_apply z⟩
      intro y hy
      have hmem : scaled f ψ (γ (γ.symm z)) (γ y) ∈ R := by
        rw [γ.apply_symm_apply]
        exact hz (γ y) ⟨y, hy, rfl⟩
      rw [h2] at hmem
      exact (unit_mul_mem_iff R u _).mp hmem
    · rintro ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      change scaled f ψ (γ x) (γ y) ∈ R
      rw [h2 x y]
      exact (unit_mul_mem_iff R u _).mpr (hx y hy)
  have h4 : (img γ L).relIndex (dualFor R (scaled f ψ) (img γ L)) = L.relIndex (dualFor R ψ L) := by
    rw [h3]
    exact AddSubgroup.relIndex_map_map_of_injective L (dualFor R ψ L) γ.injective
  have h5 : dualFor R ψ L = L → dualFor R (scaled f ψ) (img γ L) = img γ L := fun h => by
    rw [h3, h]
  have h6 : ∀ (m : ℕ) (x : V), x ∈ dualFor R ((m : K) • scaled f ψ) (img γ L) ↔
      m • x ∈ dualFor R (scaled f ψ) (img γ L) := by
    intro m x
    constructor <;> intro hx y hy
    · have := hx y hy
      change scaled f ψ (m • x) y ∈ R
      simpa [LinearMap.smul_apply, map_nsmul, nsmul_eq_mul] using this
    · have := hx y hy
      change ((m : K) • scaled f ψ) x y ∈ R
      simpa [LinearMap.smul_apply, map_nsmul, nsmul_eq_mul] using this
  have h7 : ∀ m : ℕ, L ≤ img γ L → (∀ x ∈ img γ L, m • x ∈ L) →
      dualLat R (img γ L) ≤ dualLat R L ∧ ∀ φ ∈ dualLat R L, m • φ ∈ dualLat R (img γ L) := by
    intro m hsub hmul
    refine ⟨fun φ hφ x hx => hφ x (hsub hx), fun φ hφ x hx => ?_⟩
    change m • φ x ∈ R
    rw [← map_nsmul]
    exact hφ (m • x) (hmul x hx)
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

end MO92495

theorem OMA.solution : type_of% @OMA.S_mo_92495.main := MO92495.main_proof

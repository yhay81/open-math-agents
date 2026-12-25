import OMAStatements.S_mo_419296
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_419296.main := by
  intro G H A _ _ _ π ρ z hsurj hcoc
  constructor
  · intro hker
    have hzero : z 1 = 0 := hker 1 (map_one π)
    have hwd : ∀ g₁ g₂ : G, π g₁ = π g₂ → z g₁ = z g₂ := by
      intro g₁ g₂ heq
      have h1 : π (g₂⁻¹ * g₁) = 1 := by simp [map_mul, map_inv, heq]
      have hz1 : z (g₂⁻¹ * g₁) = 0 := hker _ h1
      have hmul := hcoc g₂ (g₂⁻¹ * g₁)
      simpa [hz1, map_zero] using hmul
    let w : H → A := fun h => z (Function.surjInv hsurj h)
    have hw_eq : ∀ g : G, w (π g) = z g := fun g =>
      hwd _ _ (Function.surjInv_eq hsurj (π g))
    have hw_coc : ∀ h k : H, w (h * k) = w h + ρ h (w k) := by
      intro h k
      rcases hsurj h with ⟨g₁, rfl⟩
      rcases hsurj k with ⟨g₂, rfl⟩
      rw [← map_mul, hw_eq, hw_eq, hw_eq, hcoc]
    refine ⟨w, ⟨hw_coc, hw_eq⟩, ?_⟩
    intro w' ⟨_, hw'_eq⟩
    funext h
    rcases hsurj h with ⟨g, rfl⟩
    rw [hw'_eq, hw_eq]
  · intro ⟨w, ⟨hw_coc, hw_eq⟩, _⟩ g hg
    have hw1 : w 1 = 0 := by
      have h := hw_coc 1 1
      simp only [mul_one, map_one, AddMonoid.End.one_apply] at h
      exact left_eq_add.mp h
    rw [← hw_eq g, hg, hw1]

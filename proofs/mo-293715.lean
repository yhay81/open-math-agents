import OMAStatements.S_mo_293715
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_293715

theorem OMA.solution : type_of% @OMA.S_mo_293715.main := by
  intro M _
  constructor
  · intro hbij x
    obtain ⟨⟨x', y⟩, hxy⟩ := hbij.2 (x, 1)
    simp only [shear, Prod.mk.injEq] at hxy
    rcases hxy with ⟨hx, h1⟩
    rw [hx] at h1
    obtain ⟨⟨y', z⟩, hyz⟩ := hbij.2 (y, 1)
    simp only [shear, Prod.mk.injEq] at hyz
    rcases hyz with ⟨hy, h2⟩
    rw [hy] at h2
    refine ⟨y, h1, ?_⟩
    calc y * x = y * x * 1 := (mul_one _).symm
      _ = y * x * (y * z) := by rw [← h2]
      _ = y * (x * y) * z := by simp only [mul_assoc]
      _ = y * 1 * z := by rw [h1]
      _ = y * z := by rw [mul_one]
      _ = 1 := h2
  · intro hinv
    refine ⟨?_, ?_⟩
    · rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
      simp only [shear, Prod.mk.injEq] at h
      rcases h with ⟨rfl, hmul⟩
      obtain ⟨z, _, hzx⟩ := hinv x₁
      refine Prod.ext rfl ?_
      calc y₁ = 1 * y₁ := (one_mul _).symm
        _ = z * x₁ * y₁ := by rw [← hzx]
        _ = z * (x₁ * y₁) := mul_assoc _ _ _
        _ = z * (x₁ * y₂) := by rw [hmul]
        _ = z * x₁ * y₂ := (mul_assoc _ _ _).symm
        _ = 1 * y₂ := by rw [hzx]
        _ = y₂ := one_mul _
    · rintro ⟨x, w⟩
      obtain ⟨z, hxz, _⟩ := hinv x
      refine ⟨(x, z * w), ?_⟩
      refine Prod.ext rfl ?_
      change x * (z * w) = w
      rw [← mul_assoc, hxz, one_mul]

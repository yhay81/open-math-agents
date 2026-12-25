import OMAStatements.S_mo_165836
import Mathlib

open OMA.S_mo_165836

theorem OMA.solution : type_of% @OMA.S_mo_165836.main := by
  constructor
  · intro G _ χ norm eps hscale hdual a
    have h1 : eps χ a = χ a * (norm a)⁻¹ * eps χ 1 := by
      simpa using hscale χ a 1
    have h2 : eps χ⁻¹ a⁻¹ = χ a * norm a * eps χ⁻¹ 1 := by
      have := hscale χ⁻¹ a⁻¹ 1
      simp only [mul_one, MonoidHom.inv_apply, map_inv, inv_inv] at this
      exact this
    have h3 : eps χ a * eps χ⁻¹ a⁻¹ = (χ a) ^ 2 := by
      rw [h1, h2]
      calc (χ a * (norm a)⁻¹ * eps χ 1) * (χ a * norm a * eps χ⁻¹ 1)
          = (χ a * χ a) * ((norm a)⁻¹ * norm a) * (eps χ 1 * eps χ⁻¹ 1) := by
              simp [mul_assoc, mul_left_comm, mul_comm]
        _ = (χ a) ^ 2 := by rw [inv_mul_cancel, hdual, mul_one, mul_one, sq]
    have h4 : eps χ a * eps χ⁻¹ a = ((norm a)⁻¹) ^ 2 := by
      have h2' : eps χ⁻¹ a = (χ a)⁻¹ * (norm a)⁻¹ * eps χ⁻¹ 1 := by
        simpa [MonoidHom.inv_apply] using hscale χ⁻¹ a 1
      rw [h1, h2']
      calc (χ a * (norm a)⁻¹ * eps χ 1) * ((χ a)⁻¹ * (norm a)⁻¹ * eps χ⁻¹ 1)
          = (χ a * (χ a)⁻¹) * ((norm a)⁻¹ * (norm a)⁻¹) * (eps χ 1 * eps χ⁻¹ 1) := by
              simp [mul_assoc, mul_left_comm, mul_comm]
        _ = ((norm a)⁻¹) ^ 2 := by rw [mul_inv_cancel, hdual, one_mul, mul_one, sq]
    exact ⟨h1, h2, h3, h4⟩
  · intro d₁ d₂ d₃
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [koszulSign, mul_comm]
    · unfold koszulSign
      rw [mul_comm d₂ d₁, ← pow_add, ← two_mul, pow_mul]
      norm_num
    · unfold koszulSign
      rw [add_mul, pow_add]
    · unfold koszulSign
      rw [mul_add, pow_add]
    · unfold koszulSign
      by_cases h : Even d₁
      · rcases h with ⟨k, rfl⟩
        have he1 : Even ((k + k) * (k + k)) := ⟨2 * k * k, by ring⟩
        have he2 : Even (k + k) := ⟨k, by ring⟩
        rw [he1.neg_one_pow, he2.neg_one_pow]
      · have ho : Odd d₁ := Nat.not_even_iff_odd.mp h
        have ho1 : Odd (d₁ * d₁) := ho.mul ho
        rw [ho1.neg_one_pow, ho.neg_one_pow]

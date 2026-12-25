import OMAStatements.S_mo_335696
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_335696.main := by
  intro a b c r x₁ y₁ x₂ y₂ x₃ y₃ hab hl1 hl2 hl3 hc1 hc2 hc3
  have hquad : ∀ x y : ℝ, a * x + b * y = c → x ^ 2 + y ^ 2 = r ^ 2 →
      (a * y - b * x) ^ 2 = (a ^ 2 + b ^ 2) * r ^ 2 - c ^ 2 := by
    intro x y hl hc
    have : (a * x + b * y) ^ 2 + (a * y - b * x) ^ 2 = (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by ring
    rw [hl, hc] at this
    linarith
  have habpos : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with h | h <;> positivity
  have hdet : ∀ x y x' y' : ℝ, a * x + b * y = c → a * x' + b * y' = c →
      a * y - b * x = a * y' - b * x' → x = x' ∧ y = y' := by
    intro x y x' y' hl hl' hd
    have h1 : (a ^ 2 + b ^ 2) * (x - x') = 0 := by
      linear_combination a * (hl - hl') - b * hd
    have h2 : (a ^ 2 + b ^ 2) * (y - y') = 0 := by
      linear_combination b * (hl - hl') + a * hd
    constructor <;> [exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left habpos.ne');
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left habpos.ne')]
  let d₁ := a * y₁ - b * x₁
  let d₂ := a * y₂ - b * x₂
  let d₃ := a * y₃ - b * x₃
  have hsq12 : d₁ ^ 2 = d₂ ^ 2 := by
    have q1 := hquad x₁ y₁ hl1 hc1
    have q2 := hquad x₂ y₂ hl2 hc2
    nlinarith
  have hsq13 : d₁ ^ 2 = d₃ ^ 2 := by
    have q1 := hquad x₁ y₁ hl1 hc1
    have q3 := hquad x₃ y₃ hl3 hc3
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq12 with h12 | h12 <;>
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq13 with h13 | h13
  · exact Or.inl (hdet x₁ y₁ x₂ y₂ hl1 hl2 h12)
  · exact Or.inl (hdet x₁ y₁ x₂ y₂ hl1 hl2 h12)
  · exact Or.inr (Or.inl (hdet x₁ y₁ x₃ y₃ hl1 hl3 h13))
  · exact Or.inr (Or.inr (hdet x₂ y₂ x₃ y₃ hl2 hl3 (by linarith)))

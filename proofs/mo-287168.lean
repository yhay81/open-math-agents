import OMAStatements.S_mo_287168
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_287168.main := by
  intro K A _ _ _
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro D
    constructor
    · intro h x
      have hx := congrArg (fun f : A →ₗ[K] A ↦ f 1) (h x)
      change D (x * 1) - x * D 1 = 0 at hx
      rw [mul_one, sub_eq_zero] at hx
      rw [hx, mul_comm]
    · intro h a
      ext x
      change D (a * x) - a * D x = 0
      rw [h (a * x), h x]; ring
  · intro D h1 a b
    have hD1 : D (a * b) - a * b * D 1 = a * (D b - b * D 1) + b * (D a - a * D 1) := by
      have ha := h1 a b
      change D (a * b) - a * D b = (D (a * 1) - a * D 1) * b at ha
      rw [mul_one] at ha
      linear_combination ha
    change D (a * b * 1) - a * b * D 1 =
      a * (D (b * 1) - b * D 1) + b * (D (a * 1) - a * D 1)
    simp only [mul_one]
    exact hD1
  · intro D a b
    ext x
    change (D (a * (b * x)) - a * D (b * x)) - b * (D (a * x) - a * D x) =
      (D (b * (a * x)) - b * D (a * x)) - a * (D (b * x) - b * D x)
    rw [show a * (b * x) = b * (a * x) by ring]
    ring

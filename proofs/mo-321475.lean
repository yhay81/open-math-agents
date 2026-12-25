import OMAStatements.S_mo_321475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321475.main := by
  intro G A _ _
  constructor
  · intro f hf
    refine ⟨fun x => f x 1, fun g x => ?_⟩
    have h := hf x g 1
    rw [one_mul] at h
    calc
      f g x = (f g x + f x 1) - f x 1 := by abel
      _ = f (x * g) 1 - f x 1 := by rw [← h]
  · intro c hc
    refine ⟨fun g x => c x g 1, fun g h x => ?_⟩
    have h1 := hc x g h 1
    rw [one_mul] at h1
    calc
      c g h x = (c g h x - c (x * g) h 1 + c x (g * h) 1 - c x g 1) +
          (c (x * g) h 1 - c x (g * h) 1 + c x g 1) := by abel
      _ = 0 + (c (x * g) h 1 - c x (g * h) 1 + c x g 1) := by rw [h1]
      _ = c (x * g) h 1 - c x (g * h) 1 + c x g 1 := by abel

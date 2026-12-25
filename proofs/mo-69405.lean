import OMAStatements.S_mo_69405
import Mathlib

open OMA.S_mo_69405

theorem OMA.solution : type_of% @OMA.S_mo_69405.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M₁ M₂ X Z L e₁ e₂ ev f₁ f₂ hcompat
    refine ⟨fun a => ⟨(f₁ a, f₂ a), hcompat a⟩, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, ?_⟩
    rintro h' ⟨h1, h2, _⟩
    funext a
    apply Subtype.ext
    exact Prod.ext (h1 a) (h2 a)
  · intro M₁ M₂ M₃ X Y e₁ e₂ g₂ g₃
    refine ⟨⟨{
      toFun := fun ⟨⟨a, b⟩, h⟩ => ⟨(b, a), h.symm⟩
      invFun := fun ⟨⟨b, a⟩, h⟩ => ⟨(a, b), h.symm⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
    }⟩, ⟨{
      toFun := fun ⟨⟨⟨⟨a, b⟩, h1⟩, c⟩, h2⟩ => ⟨(a, ⟨(b, c), h2⟩), h1⟩
      invFun := fun ⟨⟨a, ⟨⟨b, c⟩, h2⟩⟩, h1⟩ => ⟨(⟨(a, b), h1⟩, c), h2⟩
      left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, ⟨⟨_, _⟩, _⟩⟩, _⟩ => rfl
    }⟩⟩
  · intro C₁ C₂ CX CL _ _ _ _ d₁ d₂ dX dL e₁ e₂ ev hc1 hc2 hcev hd1 hd2
    refine ⟨fun c₁ c₂ heq => ⟨?_, hd1 c₁, hd2 c₂⟩, fun c₁ c₁' h hhom => ?_⟩
    · rw [hc1, hc2, heq]
    · rw [← map_sub, hhom, hcev]
  · intro d₁ d₂ d₃ k m d
    ring

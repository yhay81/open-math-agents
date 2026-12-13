import OMAStatements.S_mo_308510
import Mathlib

open CategoryTheory CategoryTheory.Limits OMA.S_mo_308510

theorem OMA.solution : type_of% @OMA.S_mo_308510.main := by
  intro C _ _ X Y
  refine ⟨fun f g => ?_⟩
  by_contra hne
  let I : Type := Σ (A B : C), (A ⟶ B)
  let P : C := ∏ᶜ (fun _ : I => Y)
  let choice : (I → Bool) → (X ⟶ P) := fun s =>
    Pi.lift (fun i : I => if s i then f else g)
  have hchoice_inj : Function.Injective choice := by
    intro s₁ s₂ h
    funext i
    have hi : choice s₁ ≫ Pi.π (fun _ : I => Y) i =
        choice s₂ ≫ Pi.π (fun _ : I => Y) i := congrArg (fun k => k ≫ Pi.π _ i) h
    simp only [choice, limit.lift_π, Fan.mk_π_app] at hi
    cases hs₁ : s₁ i <;> cases hs₂ : s₂ i
    · rfl
    · rw [hs₁, hs₂] at hi
      exact absurd hi.symm hne
    · rw [hs₁, hs₂] at hi
      exact absurd hi hne
    · rfl
  let emb : (I → Bool) → I := fun s => ⟨X, P, choice s⟩
  have hemb_inj : Function.Injective emb := by
    intro s₁ s₂ h
    have h1 : (⟨P, choice s₁⟩ : Σ B : C, (X ⟶ B)) = ⟨P, choice s₂⟩ :=
      eq_of_heq (Sigma.mk.inj h).2
    have h2 : choice s₁ = choice s₂ := eq_of_heq (Sigma.mk.inj h1).2
    exact hchoice_inj h2
  have hcard : Cardinal.mk (I → Bool) ≤ Cardinal.mk I := Cardinal.mk_le_of_injective hemb_inj
  have hcantor : Cardinal.mk I < Cardinal.mk (I → Bool) := by
    have heq : Cardinal.mk (I → Bool) = 2 ^ Cardinal.mk I := by
      rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.lift_id, Cardinal.mk_bool, Cardinal.lift_id]
    rw [heq]
    exact Cardinal.cantor (Cardinal.mk I)
  exact not_lt_of_ge hcard hcantor

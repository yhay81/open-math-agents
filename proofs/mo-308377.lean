import OMAStatements.S_mo_308377
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_308377.main := by
  intro G A _ _ σ hσ1 hσmul
  let Z : AddSubgroup (G → A) :=
    { carrier := {c | ∀ g h : G, c (g * h) = c g + σ g (c h)}
      add_mem' := fun {c₁ c₂} h1 h2 g h ↦ by
        change c₁ (g * h) + c₂ (g * h) = (c₁ g + c₂ g) + σ g (c₁ h + c₂ h)
        rw [h1 g h, h2 g h, map_add]; abel
      zero_mem' := fun g h ↦ by change (0 : A) = 0 + σ g 0; simp
      neg_mem' := fun {c} hc g h ↦ by
        change -c (g * h) = -c g + σ g (-c h)
        rw [hc g h, map_neg]; abel }
  let B : AddSubgroup (G → A) :=
    { carrier := {c | ∃ a : A, ∀ g : G, c g = σ g a - a}
      add_mem' := fun {c₁ c₂} ⟨a₁, h1⟩ ⟨a₂, h2⟩ ↦
        ⟨a₁ + a₂, fun g ↦ by
          change c₁ g + c₂ g = σ g (a₁ + a₂) - (a₁ + a₂)
          rw [h1 g, h2 g, map_add]; abel⟩
      zero_mem' := ⟨0, fun g ↦ by simp⟩
      neg_mem' := fun {c} ⟨a, ha⟩ ↦
        ⟨-a, fun g ↦ by
          change -c g = σ g (-a) - (-a)
          rw [ha g, map_neg]; abel⟩ }
  refine ⟨Z, B, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl, ?_, ?_⟩
  · rintro c ⟨a, ha⟩ g h
    rw [ha (g * h), ha g, ha h, hσmul g h a, map_sub]
    abel
  · intro htriv
    constructor
    · refine (AddSubgroup.eq_bot_iff_forall B).mpr ?_
      rintro c ⟨a, ha⟩
      funext g
      rw [ha g, htriv g a, sub_self]; rfl
    · intro c
      change (∀ g h : G, c (g * h) = c g + σ g (c h)) ↔ _
      simp [htriv]

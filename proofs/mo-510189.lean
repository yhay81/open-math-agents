import OMAStatements.S_mo_510189

open OMA.S_mo_510189

namespace OMA_Helpers

private lemma walk_color_eq_or_neg {V : Type} {G : SimpleGraph V}
    {c c' : V → Bool} (hc : IsProper2Coloring G c) (hc' : IsProper2Coloring G c')
    {u v : V} (p : G.Walk u v) :
    (c' u = c u → c' v = c v) ∧ (c' u = !(c u) → c' v = !(c v)) := by
  induction p with
  | nil => exact ⟨id, id⟩
  | @cons a b d hab p ih =>
      have hab_c : c b = !(c a) := by
        have h := hc a b hab
        cases ha : c a <;> cases hb : c b <;> simp_all
      have hab_c' : c' b = !(c' a) := by
        have h := hc' a b hab
        cases ha : c' a <;> cases hb : c' b <;> simp_all
      constructor
      · intro h
        apply ih.1
        rw [hab_c', h, hab_c]
      · intro h
        apply ih.2
        rw [hab_c', h, hab_c]

private lemma proper2Colorings_exact_two {V : Type} (G : SimpleGraph V)
    (hV : Nonempty V) (hconn : G.Connected)
    (c : V → Bool) (hc : IsProper2Coloring G c) :
    c ≠ (fun v => !(c v)) ∧
    IsProper2Coloring G (fun v => !(c v)) ∧
    ∀ c' : V → Bool, IsProper2Coloring G c' → c' = c ∨ c' = (fun v => !(c v)) := by
  rcases hV with ⟨v₀⟩
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have h0 := congrFun heq v₀
    cases h : c v₀ <;> simp [h] at h0
  · intro u v huv
    have h := hc u v huv
    cases hu : c u <;> cases hv : c v <;> simp_all
  · intro c' hc'
    cases h0 : (c' v₀ == c v₀)
    · right
      have hneq : c' v₀ = !(c v₀) := by
        cases h1 : c' v₀ <;> cases h2 : c v₀ <;> simp_all
      funext v
      rcases hconn v₀ v with ⟨p⟩
      exact (walk_color_eq_or_neg hc hc' p).2 hneq
    · left
      have heq : c' v₀ = c v₀ := by
        cases h1 : c' v₀ <;> cases h2 : c v₀ <;> simp_all
      funext v
      rcases hconn v₀ v with ⟨p⟩
      exact (walk_color_eq_or_neg hc hc' p).1 heq

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_510189.main := by
  refine ⟨fun V G hV hconn c hc => OMA_Helpers.proper2Colorings_exact_two G hV hconn c hc, ?_⟩
  intro Ω V G hΩ hT
  dsimp only
  have hfiber : ∀ T : Ω,
      ∃ x₁ x₂ : { p : (T : Ω) × (V T → Bool) // IsProper2Coloring (G p.1) p.2 },
        x₁ ≠ x₂ ∧ x₁.1.1 = T ∧ x₂.1.1 = T ∧
        ∀ x : { p : (T : Ω) × (V T → Bool) // IsProper2Coloring (G p.1) p.2 },
          x.1.1 = T → x = x₁ ∨ x = x₂ := by
    intro T
    obtain ⟨hVT, hconn, c, hc⟩ := hT T
    obtain ⟨hne, hflip, hall⟩ := OMA_Helpers.proper2Colorings_exact_two (G T) hVT hconn c hc
    let x₁ : { p : (T : Ω) × (V T → Bool) // IsProper2Coloring (G p.1) p.2 } := ⟨⟨T, c⟩, hc⟩
    let x₂ : { p : (T : Ω) × (V T → Bool) // IsProper2Coloring (G p.1) p.2 } :=
      ⟨⟨T, fun v => !(c v)⟩, hflip⟩
    refine ⟨x₁, x₂, ?_, rfl, rfl, ?_⟩
    · intro heq
      apply hne
      have h1 := congrArg Subtype.val heq
      have h2 := eq_of_heq (Sigma.ext_iff.mp h1).2
      exact h2
    · rintro ⟨⟨T', c'⟩, hc'⟩ hT'
      dsimp only at hT'
      subst hT'
      rcases hall c' hc' with rfl | rfl
      · left; rfl
      · right; rfl
  refine ⟨hfiber, ?_⟩
  rintro ⟨F, hF⟩
  rcases hΩ with ⟨T₀⟩
  rcases hfiber T₀ with ⟨x₁, x₂, hne, h1, h2, _⟩
  apply hne
  calc x₁ = F x₁.1.1 := (hF x₁).symm
    _ = F T₀ := by rw [h1]
    _ = F x₂.1.1 := by rw [h2]
    _ = x₂ := hF x₂

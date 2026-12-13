import OMAStatements.S_mo_349659
import Mathlib.Data.Finite.Prod

open OMA.S_mo_349659

theorem OMA.solution : type_of% @OMA.S_mo_349659.main := by
  intro G _
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨⊥, rfl⟩, ?_, ?_⟩
    · intro H K hKH hH
      rw [Set.mem_singleton_iff] at hH ⊢
      subst hH
      exact le_bot_iff.mp hKH
    · intro g H hH
      rw [Set.mem_singleton_iff] at hH ⊢
      subst hH
      exact Subgroup.map_bot _
  · refine ⟨⟨⊥, ?_⟩, ?_, ?_⟩
    · change Finite (⊥ : Subgroup G)
      exact Finite.of_subsingleton
    · intro H K hKH hH
      change Finite H at hH
      change Finite K
      let incl : K → H := fun x => ⟨x.1, hKH x.2⟩
      exact Finite.of_injective incl fun a b hab => Subtype.ext (congrArg (fun x : H => x.1) hab)
    · intro g H hH
      change Finite H at hH
      change Finite (H.map (conjHom g))
      let f : H → H.map (conjHom g) := fun x =>
        ⟨conjHom g x.1, x.1, x.2, rfl⟩
      have hf : Function.Surjective f := by
        rintro ⟨y, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
      exact Finite.of_surjective f hf
  · intro 𝒞 h𝒞
    refine ⟨⟨⊥, fun ℱ hℱ => ?_⟩, ?_, ?_⟩
    · obtain ⟨⟨H, hH⟩, hsub, _⟩ := h𝒞 ℱ hℱ
      exact hsub H ⊥ bot_le hH
    · intro H K hKH hH ℱ hℱ
      exact (h𝒞 ℱ hℱ).2.1 H K hKH (hH ℱ hℱ)
    · intro g H hH ℱ hℱ
      exact (h𝒞 ℱ hℱ).2.2 g H (hH ℱ hℱ)

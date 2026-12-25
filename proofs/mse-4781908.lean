import OMAStatements.S_mse_4781908
import Mathlib

open OMA.S_mse_4781908

theorem OMA.solution : type_of% @OMA.S_mse_4781908.main := by
  intro V _ G k
  constructor
  · rintro ⟨S, hdom, hcard⟩
    let A : Finset (V × Bool) := S.image (fun v => (v, false))
    let B : Finset (V × Bool) := S.image (fun v => (v, true))
    refine ⟨A, B, ?_, ?_, ?_⟩
    · rintro ⟨v, b⟩
      rcases hdom v with ⟨u, hu, rfl | hadj⟩
      · refine ⟨(u, false), Finset.mem_image_of_mem _ hu, ?_⟩
        cases b
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨rfl, Bool.false_ne_true⟩)
      · exact ⟨(u, false), Finset.mem_image_of_mem _ hu, Or.inr (Or.inl hadj)⟩
    · rintro ⟨v, b⟩
      rcases hdom v with ⟨u, hu, rfl | hadj⟩
      · refine ⟨(u, true), Finset.mem_image_of_mem _ hu, ?_⟩
        cases b
        · exact Or.inr (Or.inr ⟨rfl, Bool.false_ne_true.symm⟩)
        · exact Or.inl rfl
      · exact ⟨(u, true), Finset.mem_image_of_mem _ hu, Or.inr (Or.inl hadj)⟩
    · have hA : A.card = S.card :=
        Finset.card_image_of_injective S fun _ _ h => (Prod.mk.inj h).1
      have hB : B.card = S.card :=
        Finset.card_image_of_injective S fun _ _ h => (Prod.mk.inj h).1
      have hAB : A ∩ B = ∅ := by
        ext ⟨v, b⟩
        simp only [A, B, Finset.mem_inter, Finset.mem_image, Prod.mk.injEq, Finset.notMem_empty,
          iff_false, not_and]
        rintro ⟨_, _, _, hb1⟩ ⟨_, _, _, hb2⟩
        rw [← hb1] at hb2
        exact Bool.false_ne_true hb2.symm
      rw [hA, hB, hAB, Finset.card_empty]
      omega
  · rintro ⟨A, B, hA, hB, hle⟩
    let SA : Finset V := A.image Prod.fst
    let SB : Finset V := B.image Prod.fst
    have hdomA : dominates G SA := by
      intro v
      rcases hA (v, false) with ⟨⟨u, b⟩, hu, heq | (hadj | ⟨huv, _⟩)⟩
      · exact ⟨u, Finset.mem_image_of_mem _ hu, Or.inl (Prod.mk.inj heq).1⟩
      · exact ⟨u, Finset.mem_image_of_mem _ hu, Or.inr hadj⟩
      · exact ⟨u, Finset.mem_image_of_mem _ hu, Or.inl huv⟩
    have hdomB : dominates G SB := by
      intro v
      rcases hB (v, false) with ⟨⟨u, b⟩, hu, heq | (hadj | ⟨huv, _⟩)⟩
      · exact ⟨u, Finset.mem_image_of_mem _ hu, Or.inl (Prod.mk.inj heq).1⟩
      · exact ⟨u, Finset.mem_image_of_mem _ hu, Or.inr hadj⟩
      · exact ⟨u, Finset.mem_image_of_mem _ hu, Or.inl huv⟩
    have hcA : SA.card ≤ A.card := Finset.card_image_le
    have hcB : SB.card ≤ B.card := Finset.card_image_le
    by_cases hSA : SA.card ≤ k
    · exact ⟨SA, hdomA, hSA⟩
    · exact ⟨SB, hdomB, by omega⟩

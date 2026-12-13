import OMAStatements.S_mo_304854
import Mathlib

open OMA.S_mo_304854

namespace OMA_Helpers

private lemma almostSubset_trans {A B C : Set ℕ}
    (hAB : AlmostSubset A B) (hBC : AlmostSubset B C) : AlmostSubset A C := by
  have hsub : A \ C ⊆ (A \ B) ∪ (B \ C) := by
    intro x hx
    by_cases hxB : x ∈ B
    · exact Or.inr ⟨hxB, hx.2⟩
    · exact Or.inl ⟨hx.1, hxB⟩
  exact (hAB.union hBC).subset hsub

private lemma preGap_comp {I' I J' J : Type}
    [LinearOrder I'] [LinearOrder I] [LinearOrder J'] [LinearOrder J]
    {A : I → Set ℕ} {B : J → Set ℕ} (hAB : IsPreGap A B)
    (f : I' ↪o I) (g : J' ↪o J) : IsPreGap (A ∘ f) (B ∘ g) := by
  refine ⟨fun i₁ i₂ h => hAB.1 (f i₁) (f i₂) (f.strictMono h),
    fun j₁ j₂ h => hAB.2.1 (g j₁) (g j₂) (g.strictMono h),
    fun i j => hAB.2.2 (f i) (g j)⟩

private lemma preGap_mono_A {I J : Type} [LinearOrder I] [LinearOrder J]
    {A : I → Set ℕ} {B : J → Set ℕ} (hAB : IsPreGap A B)
    {i₁ i₂ : I} (hle : i₁ ≤ i₂) : AlmostSubset (A i₁) (A i₂) := by
  rcases hle.eq_or_lt with rfl | hlt
  · simp [AlmostSubset]
  · exact (hAB.1 i₁ i₂ hlt).1

private lemma preGap_anti_B {I J : Type} [LinearOrder I] [LinearOrder J]
    {A : I → Set ℕ} {B : J → Set ℕ} (hAB : IsPreGap A B)
    {j₁ j₂ : J} (hle : j₁ ≤ j₂) : AlmostSubset (B j₂) (B j₁) := by
  rcases hle.eq_or_lt with rfl | hlt
  · simp [AlmostSubset]
  · exact (hAB.2.1 j₁ j₂ hlt).1

private lemma cofinal_separated_iff {I' I J' J : Type}
    [LinearOrder I'] [LinearOrder I] [LinearOrder J'] [LinearOrder J]
    (A : I → Set ℕ) (B : J → Set ℕ) (f : I' ↪o I) (g : J' ↪o J)
    (hf : ∀ i : I, ∃ i' : I', i ≤ f i') (hg : ∀ j : J, ∃ j' : J', j ≤ g j')
    (hAB : IsPreGap A B) :
    IsPreGap (A ∘ f) (B ∘ g) ∧ (IsSeparated A B ↔ IsSeparated (A ∘ f) (B ∘ g)) := by
  refine ⟨preGap_comp hAB f g, ?_⟩
  constructor
  · rintro ⟨C, hAC, hCB⟩
    exact ⟨C, fun i' => hAC (f i'), fun j' => hCB (g j')⟩
  · rintro ⟨C, hAC, hCB⟩
    refine ⟨C, fun i => ?_, fun j => ?_⟩
    · obtain ⟨i', hi'⟩ := hf i
      exact almostSubset_trans (preGap_mono_A hAB hi') (hAC i')
    · obtain ⟨j', hj'⟩ := hg j
      exact almostSubset_trans (hCB j') (preGap_anti_B hAB hj')

private lemma no_preGap_mono {I₀ I J : Type}
    [LinearOrder I₀] [LinearOrder I] [LinearOrder J]
    (hemb : Nonempty (I₀ ↪o I))
    (hno : ¬ ∃ (A : I₀ → Set ℕ) (B : J → Set ℕ), IsPreGap A B) :
    (¬ ∃ (A : I → Set ℕ) (B : J → Set ℕ), IsPreGap A B) ∧
      ∀ (A : I → Set ℕ) (B : J → Set ℕ), IsPreGap A B → IsSeparated A B := by
  obtain ⟨f⟩ := hemb
  have hnoI : ¬ ∃ (A : I → Set ℕ) (B : J → Set ℕ), IsPreGap A B := by
    rintro ⟨A, B, hAB⟩
    exact hno ⟨A ∘ f, B, preGap_comp hAB f (RelEmbedding.refl (· ≤ ·))⟩
  exact ⟨hnoI, fun A B hAB => absurd ⟨A, B, hAB⟩ hnoI⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_304854.main :=
  ⟨fun A B f g hf hg hAB => OMA_Helpers.cofinal_separated_iff A B f g hf hg hAB,
   fun hemb hno => OMA_Helpers.no_preGap_mono hemb hno⟩

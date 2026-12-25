import OMAStatements.S_mo_251085
import Mathlib

namespace MO251085

open OMA.S_mo_251085

private lemma main_proof : ∀ (V : Type) [DecidableEq V] (N K K' : Set (Finset V)) (σ τ : Finset V) (v : V),
    IsComplex N → IsComplex K → N ⊆ K → N ⊆ K' → IsFlip K K' σ τ →
    (∀ ρ ∈ K, v ∉ ρ) → v ∉ τ →
    IsComplex K' ∧
    stellar K σ v = stellar K' τ v ∧
    IsComplex (stellar K σ v) ∧
    N ⊆ stellar K σ v ∧
    StellarMove N K (stellar K σ v) ∧
    StellarMove N K' (stellar K σ v) := by
  intro V _ N K K' σ τ v hN hK hNK hNK' hflip hvK hvτ
  obtain ⟨hσne, hdis, hσK, hτnK, hlink, hK'eq⟩ := hflip
  have hτne : τ.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    subst hempty
    have : ∅ ∈ K := hK σ hσK ∅ (Finset.empty_subset _)
    exact hτnK this
  have hτK' : τ ∈ K' := by
    rw [hK'eq]
    right
    exact ⟨∅, τ, Finset.empty_ssubset.mpr hσne, Finset.Subset.rfl, by simp⟩
  have hvK' : ∀ ρ ∈ K', v ∉ ρ := by
    intro ρ hρ hvρ
    rw [hK'eq] at hρ
    rcases hρ with ⟨hρK, _⟩ | ⟨α, β, hα, hβ, rfl⟩
    · exact hvK ρ hρK hvρ
    · rcases Finset.mem_union.mp hvρ with hvα | hvβ
      · exact hvK σ hσK (hα.subset hvα)
      · exact hvτ (hβ hvβ)
  have hK'c : IsComplex K' := by
    intro ρ hρ ρ' hsub
    rw [hK'eq] at hρ ⊢
    rcases hρ with ⟨hρK, hns⟩ | ⟨α, β, hα, hβ, rfl⟩
    · exact Or.inl ⟨hK ρ hρK ρ' hsub, fun hs => hns (hs.trans hsub)⟩
    · right
      refine ⟨ρ' ∩ α, ρ' ∩ β,
        lt_of_le_of_lt Finset.inter_subset_right hα,
        Finset.inter_subset_right.trans hβ, ?_⟩
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hx
        rcases Finset.mem_union.mp (hsub hx) with h1 | h2
        · exact Or.inl ⟨hx, h1⟩
        · exact Or.inr ⟨hx, h2⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hst_eq : stellar K σ v = stellar K' τ v := by
    ext ρ
    constructor
    · rintro (⟨hρK, hns⟩ | ⟨hvρ, hρK, hns, hunK⟩)
      · left
        refine ⟨by rw [hK'eq]; exact Or.inl ⟨hρK, hns⟩, fun hτs => hτnK (hK ρ hρK τ hτs)⟩
      · right
        have hρ'K' : ρ.erase v ∈ K' := by rw [hK'eq]; exact Or.inl ⟨hρK, hns⟩
        have hnt : ¬ τ ⊆ ρ.erase v := fun hτs => hτnK (hK _ hρK τ hτs)
        refine ⟨hvρ, hρ'K', hnt, ?_⟩
        rw [hK'eq]
        right
        refine ⟨ρ.erase v ∩ σ, τ, ?_, ?_, ?_⟩
        · exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun heq =>
            hns (heq ▸ Finset.inter_subset_left)⟩
        · exact Finset.Subset.rfl
        · ext x
          simp only [Finset.mem_union, Finset.mem_inter]
          constructor
          · rintro (hx | hxτ)
            · have hsub_eq : (ρ.erase v \ σ) ⊆ τ := by
                have h := (hlink (ρ.erase v \ σ)).mp ⟨Finset.sdiff_disjoint, by
                  have hsub : (ρ.erase v \ σ) ∪ σ ⊆ ρ.erase v ∪ σ := by
                    intro y hy; rcases Finset.mem_union.mp hy with hy1 | hy2
                    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp hy1).1
                    · exact Finset.mem_union_right _ hy2
                  exact hK _ hunK _ hsub⟩
                exact h.subset
              by_cases hxσ : x ∈ σ
              · exact Or.inl ⟨hx, hxσ⟩
              · exact Or.inr (hsub_eq (Finset.mem_sdiff.mpr ⟨hx, hxσ⟩))
            · exact Or.inr hxτ
          · rintro (⟨hx, _⟩ | hxτ)
            · exact Or.inl hx
            · exact Or.inr hxτ
    · rintro (⟨hρK', hnt⟩ | ⟨hvρ, hρ'K', hnt, hunK'⟩)
      · rw [hK'eq] at hρK'
        rcases hρK' with ⟨hρK, hns⟩ | ⟨α, β, hα, hβ, rfl⟩
        · exact Or.inl ⟨hρK, hns⟩
        · have hβs : β ⊂ τ := Finset.ssubset_iff_subset_ne.mpr ⟨hβ, fun heq =>
            hnt (heq ▸ Finset.subset_union_right)⟩
          have hβσ : Disjoint β σ ∧ β ∪ σ ∈ K := (hlink β).mpr hβs
          have hsub : α ∪ β ⊆ β ∪ σ := fun x hx => by
            rcases Finset.mem_union.mp hx with hxα | hxβ
            · exact Finset.mem_union_right _ (hα.subset hxα)
            · exact Finset.mem_union_left _ hxβ
          refine Or.inl ⟨hK _ hβσ.2 _ hsub, fun hs => ?_⟩
          have hαeq : α = σ := Finset.Subset.antisymm hα.subset fun x hxσ => by
            rcases Finset.mem_union.mp (hs hxσ) with hxα | hxβ
            · exact hxα
            · exact absurd hxβ (fun h => Finset.disjoint_left.mp hdis hxσ (hβ h))
          exact hα.ne hαeq
      · rw [hK'eq] at hρ'K' hunK'
        right
        refine ⟨hvρ, ?_, ?_, ?_⟩
        · rcases hρ'K' with ⟨hρK, _⟩ | ⟨α, β, hα, hβ, heq⟩
          · exact hρK
          · have hβs : β ⊂ τ := Finset.ssubset_iff_subset_ne.mpr ⟨hβ, fun h =>
              hnt (heq ▸ h ▸ Finset.subset_union_right)⟩
            have hβσ := (hlink β).mpr hβs
            exact hK _ hβσ.2 _ (by
              rw [heq]; intro x hx; rcases Finset.mem_union.mp hx with hx1 | hx2
              · exact Finset.mem_union_right _ (hα.subset hx1)
              · exact Finset.mem_union_left _ hx2)
        · rcases hρ'K' with ⟨_, hns⟩ | ⟨α, β, hα, hβ, heq⟩
          · exact hns
          · intro hs
            have hαeq : α = σ := Finset.Subset.antisymm hα.subset fun x hxσ => by
              have hx := hs hxσ; rw [heq] at hx
              rcases Finset.mem_union.mp hx with hxα | hxβ
              · exact hxα
              · exact absurd hxβ (fun h => Finset.disjoint_left.mp hdis hxσ (hβ h))
            exact hα.ne hαeq
        · rcases hunK' with ⟨hK1, hns⟩ | ⟨α, β, hα, hβ, heq⟩
          · exact absurd (hK _ hK1 τ Finset.subset_union_right) hτnK
          · have hβ_eq : β = τ := by
              apply Finset.Subset.antisymm hβ
              intro x hxτ
              have : x ∈ ρ.erase v ∪ τ := Finset.mem_union_right _ hxτ
              rw [heq] at this
              rcases Finset.mem_union.mp this with hxα | hxβ
              · exact absurd hxτ (Finset.disjoint_left.mp hdis (hα.subset hxα))
              · exact hxβ
            -- We have `ρ.erase v \ τ ⊆ α ⊂ σ`, so `ρ.erase v ⊆ α ∪ (ρ.erase v ∩ τ)`.
            have hsub_u : ρ.erase v ∪ σ ⊆ (ρ.erase v ∩ τ) ∪ σ := by
              intro x hx; rcases Finset.mem_union.mp hx with hxρ | hxσ
              · by_cases hxτ : x ∈ τ
                · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxρ, hxτ⟩)
                · have hmem : x ∈ α ∪ β := heq ▸ Finset.mem_union_left _ hxρ
                  rcases Finset.mem_union.mp hmem with hxα | hxβ
                  · exact Finset.mem_union_right _ (hα.subset hxα)
                  · exact absurd (hβ hxβ) hxτ
              · exact Finset.mem_union_right _ hxσ
            have hprop : ρ.erase v ∩ τ ⊂ τ := Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.inter_subset_right, fun h => hnt (h ▸ Finset.inter_subset_left)⟩
            exact hK _ ((hlink _).mpr hprop).2 _ hsub_u
  have hst_c : IsComplex (stellar K σ v) := by
    intro ρ hρ ρ' hsub
    rcases hρ with ⟨hρK, hns⟩ | ⟨hvρ, hρK, hns, hunK⟩
    · exact Or.inl ⟨hK ρ hρK ρ' hsub, fun hs => hns (hs.trans hsub)⟩
    · by_cases hvρ' : v ∈ ρ'
      · right
        have her : ρ'.erase v ⊆ ρ.erase v := Finset.erase_subset_erase v hsub
        refine ⟨hvρ', hK _ hρK _ her, fun hs => hns (hs.trans her),
          hK _ hunK _ (Finset.union_subset_union her Finset.Subset.rfl)⟩
      · left
        have her : ρ' ⊆ ρ.erase v := fun x hx => Finset.mem_erase.mpr ⟨fun h => hvρ' (h ▸ hx), hsub hx⟩
        exact ⟨hK _ hρK _ her, fun hs => hns (hs.trans her)⟩
  have hσnN : σ ∉ N := by
    intro hσN
    have hσK' : σ ∈ K' := hNK' hσN
    rw [hK'eq] at hσK'
    rcases hσK' with ⟨_, hns⟩ | ⟨α, β, hα, hβ, heq⟩
    · exact hns Finset.Subset.rfl
    · have : σ ⊆ α := fun x hxσ => by
        have := heq ▸ hxσ
        rcases Finset.mem_union.mp this with hxα | hxβ
        · exact hxα
        · exact absurd (hβ hxβ) (Finset.disjoint_left.mp hdis hxσ)
      exact hα.ne (Finset.Subset.antisymm hα.subset this)
  have hτnN : τ ∉ N := fun hτN => hτnK (hNK hτN)
  have hNsub : N ⊆ stellar K σ v := fun ρ hρN =>
    Or.inl ⟨hNK hρN, fun hs => hσnN (hN ρ hρN σ hs)⟩
  exact ⟨hK'c, hst_eq, hst_c, hNsub,
    ⟨σ, v, hσK, hσne, hσnN, hvK, rfl⟩,
    ⟨τ, v, hτK', hτne, hτnN, hvK', hst_eq⟩⟩

end MO251085

theorem OMA.solution : type_of% @OMA.S_mo_251085.main := MO251085.main_proof

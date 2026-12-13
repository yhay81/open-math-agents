import OMAStatements.S_mo_368579

namespace MO368579Proof

open Cardinal OMA.S_mo_368579

private lemma card_family_le_pow (α : Type) (μ : Cardinal.{0}) (_ : ℵ₀ ≤ #α) (hμ : μ < #α)
    (A : Set (Set α)) (hsize : ∀ X ∈ A, #X = #α)
    (hinter : ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → #(X ∩ Y : Set α) < μ) :
    #A ≤ (#α) ^ μ := by
  let L : Type := μ.out
  have hL : #L = μ := Cardinal.mk_out μ
  have hex : ∀ X : A, ∃ f : L ↪ α, Set.range f ⊆ X.1 := by
    intro X
    have hle : #L ≤ #X.1 := by
      rw [hL, hsize X.1 X.2]
      exact hμ.le
    obtain ⟨e⟩ : Nonempty (L ↪ X.1) := hle
    refine ⟨e.trans (Function.Embedding.subtype X.1), ?_⟩
    rintro _ ⟨l, rfl⟩
    exact (e l).2
  let pick : A → (L → α) := fun X => ⇑(Classical.choose (hex X))
  have hpick_inj : Function.Injective pick := by
    intro X Y hXY
    by_contra hne
    have hX_inj : Function.Injective (pick X) := (Classical.choose (hex X)).injective
    have hsubX : Set.range (pick X) ⊆ X.1 := Classical.choose_spec (hex X)
    have hsubY : Set.range (pick X) ⊆ Y.1 := hXY ▸ Classical.choose_spec (hex Y)
    have hsub : Set.range (pick X) ⊆ X.1 ∩ Y.1 := Set.subset_inter hsubX hsubY
    have hcard_range : #(Set.range (pick X)) = μ := by
      rw [Cardinal.mk_range_eq (pick X) hX_inj, hL]
    have hle_inter : μ ≤ #(X.1 ∩ Y.1 : Set α) := by
      rw [← hcard_range]
      exact Cardinal.mk_le_mk_of_subset hsub
    have hlt_inter : #(X.1 ∩ Y.1 : Set α) < μ :=
      hinter X.1 X.2 Y.1 Y.2 (fun h => hne (Subtype.ext h))
    exact not_lt_of_ge hle_inter hlt_inter
  have hle_fun : #A ≤ #(L → α) := Cardinal.mk_le_of_injective hpick_inj
  simpa only [Cardinal.mk_arrow, Cardinal.lift_id, hL] using hle_fun

private theorem main_proof :
    (∀ (α : Type) (μ : Cardinal.{0}), ℵ₀ ≤ #α → μ < #α →
      ∀ A : Set (Set α),
        (∀ X ∈ A, #X = #α) →
        (∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → #(X ∩ Y : Set α) < μ) →
        #A ≤ (#α) ^ μ) ∧
    (∀ (α : Type), (∀ μ < #α, (#α) ^ μ ≤ #α) → ¬ IsIntersectionallyStrange α) ∧
    ¬ IsIntersectionallyStrange ℕ := by
  have hnot_of_pow : ∀ (α : Type), (∀ μ < #α, (#α) ^ μ ≤ #α) → ¬ IsIntersectionallyStrange α := by
    intro α hpow ⟨hinf, μ, hμ, A, hsize, hbig, hinter⟩
    have hle := (card_family_le_pow α μ hinf hμ A hsize hinter).trans (hpow μ hμ)
    exact not_lt_of_ge hle hbig
  refine ⟨card_family_le_pow, hnot_of_pow, ?_⟩
  apply hnot_of_pow ℕ
  intro μ hμ
  rw [Cardinal.mk_nat] at hμ ⊢
  obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp hμ
  rw [Cardinal.power_natCast]
  exact Cardinal.power_nat_le le_rfl

end MO368579Proof

theorem OMA.solution : type_of% @OMA.S_mo_368579.main := MO368579Proof.main_proof

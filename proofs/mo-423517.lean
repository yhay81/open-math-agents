import OMAStatements.S_mo_423517

namespace OMA.S_mo_423517_Proof

open OMA.S_mo_423517

private lemma M_iff (Γ : Set (Ordinal.{0} → Set Ordinal.{0} → Prop)) (P : Set Ordinal.{0})
    (ξ κ : Ordinal.{0}) :
    κ ∈ M Γ P ξ ↔ κ ∈ P ∧ ∀ β < ξ, Indescribable Γ (M Γ P β) κ := by
  rw [M]
  rfl

end OMA.S_mo_423517_Proof

theorem OMA.solution : type_of% @OMA.S_mo_423517.main := by
  intro Γ P htrue
  open OMA.S_mo_423517 OMA.S_mo_423517_Proof in
  have h0 : M Γ P 0 = P := by
    ext κ
    rw [M_iff]
    simp [not_lt_of_ge (zero_le : (0 : Ordinal.{0}) ≤ _)]
  have hmono : ∀ β ξ, β ≤ ξ → M Γ P ξ ⊆ M Γ P β := by
    intro β ξ hβξ κ hκ
    rw [M_iff] at hκ ⊢
    exact ⟨hκ.1, fun γ hγ => hκ.2 γ (lt_of_lt_of_le hγ hβξ)⟩
  have hle : ∀ ξ, ∀ κ ∈ M Γ P ξ, ξ ≤ κ := by
    intro ξ
    induction ξ using WellFoundedLT.induction with
    | ind ξ ih =>
      intro κ hκ
      rw [M_iff] at hκ
      by_contra hlt
      push Not at hlt
      obtain ⟨π, hπM, hπlt, _⟩ := hκ.2 κ hlt (fun _ _ => True) htrue ∅ trivial
      exact absurd (lt_of_le_of_lt (ih κ hlt π hπM) hπlt) (lt_irrefl κ)
  have hpart2 : ∀ β ξ, β < ξ → ∀ κ ∈ M Γ P ξ, ∀ φ ∈ Γ, ∀ A : Set Ordinal.{0},
      φ κ (A ∩ Set.Iio κ) →
        ∃ π, IsLeast {ρ | ρ ∈ M Γ P β ∧ φ ρ (A ∩ Set.Iio ρ)} π ∧ π < κ ∧
          π ∉ M Γ P (Order.succ β) := by
    intro β ξ hβξ κ hκ φ hφ A hφκ
    rw [M_iff] at hκ
    obtain ⟨ρ₀, hρ₀M, hρ₀lt, hρ₀φ⟩ := hκ.2 β hβξ φ hφ A hφκ
    let S : Set Ordinal.{0} := {ρ | ρ ∈ M Γ P β ∧ φ ρ (A ∩ Set.Iio ρ)}
    have hne : S.Nonempty := ⟨ρ₀, hρ₀M, hρ₀φ⟩
    obtain ⟨π, hπS, hπmin⟩ := wellFounded_lt.has_min S hne
    refine ⟨π, ⟨hπS, fun ρ hρ => not_lt.mp (hπmin ρ hρ)⟩,
      lt_of_le_of_lt (not_lt.mp (hπmin ρ₀ ⟨hρ₀M, hρ₀φ⟩)) hρ₀lt, ?_⟩
    intro hπ_succ
    rw [M_iff] at hπ_succ
    obtain ⟨ρ, hρM, hρlt, hρφ⟩ := hπ_succ.2 β (Order.lt_succ β) φ hφ A hπS.2
    exact hπmin ρ ⟨hρM, hρφ⟩ hρlt
  have hpart3 : ∀ Δ : Set (Ordinal.{0} → Set Ordinal.{0} → Prop), Expresses Γ Δ P →
      ∀ κ ∈ P, Indescribable Δ P κ →
        (∀ ξ ≤ κ, κ ∈ M Γ P ξ) ∧ ∀ β < κ, ∃ π < κ, π ∈ M Γ P β ∧ π ∉ M Γ P (Order.succ β) := by
    intro Δ hexp κ hκP hκind
    have hmem : ∀ ξ ≤ κ, κ ∈ M Γ P ξ := by
      intro ξ
      induction ξ using WellFoundedLT.induction with
      | ind ξ ih =>
        intro hξκ
        rw [M_iff]
        refine ⟨hκP, fun β hβξ φ hφ A hφκ => ?_⟩
        have hβκ : β < κ := lt_of_lt_of_le hβξ hξκ
        obtain ⟨ψ, hψΔ, B, hψ⟩ := hexp φ hφ A β
        have hψκ : ψ κ (B ∩ Set.Iio κ) := (hψ κ hκP).mpr ⟨hβκ, hφκ, ih β hβξ hβκ.le⟩
        obtain ⟨π, hπP, hπlt, hψπ⟩ := hκind ψ hψΔ B hψκ
        obtain ⟨_, hφπ, hπM⟩ := (hψ π hπP).mp hψπ
        exact ⟨π, hπM, hπlt, hφπ⟩
    refine ⟨hmem, fun β hβκ => ?_⟩
    obtain ⟨π, hπ_least, hπlt, hπ_not⟩ := hpart2 β κ hβκ κ (hmem κ le_rfl) (fun _ _ => True) htrue ∅ trivial
    exact ⟨π, hπlt, hπ_least.1.1, hπ_not⟩
  exact ⟨⟨h0, hmono, hle⟩, hpart2, hpart3⟩

import OMAStatements.S_mo_77183
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

theorem OMA.solution : type_of% @OMA.S_mo_77183.main := by
  intro V _ _ E depth D val hlt hD
  let V' : Type := V ⊕ Σ e : {e // e ∈ E}, Fin (depth e.1.2 - depth e.1.1 - 1)
  let depth' : V' → ℕ := fun x =>
    match x with
    | Sum.inl v => depth v
    | Sum.inr ⟨e, k⟩ => depth e.1.1 + k.1 + 1
  let val' : V' → Bool := fun x =>
    match x with
    | Sum.inl v => val v
    | Sum.inr ⟨e, _⟩ => val e.1.1
  let E' : V' → V' → Prop := fun a b =>
    (∃ (e : {e // e ∈ E}), depth e.1.2 = depth e.1.1 + 1 ∧
      a = Sum.inl e.1.1 ∧ b = Sum.inl e.1.2) ∨
    (∃ (e : {e // e ∈ E}) (k : Fin (depth e.1.2 - depth e.1.1 - 1)),
      k.1 = 0 ∧ a = Sum.inl e.1.1 ∧ b = Sum.inr ⟨e, k⟩) ∨
    (∃ (e : {e // e ∈ E}) (k₁ k₂ : Fin (depth e.1.2 - depth e.1.1 - 1)),
      k₂.1 = k₁.1 + 1 ∧ a = Sum.inr ⟨e, k₁⟩ ∧ b = Sum.inr ⟨e, k₂⟩) ∨
    (∃ (e : {e // e ∈ E}) (k : Fin (depth e.1.2 - depth e.1.1 - 1)),
      k.1 + 1 = depth e.1.2 - depth e.1.1 - 1 ∧ a = Sum.inr ⟨e, k⟩ ∧ b = Sum.inl e.1.2)
  refine ⟨V', inferInstance, E', depth', val', Sum.inl, Sum.inl_injective, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- emb preserves depth and val
    intro v
    exact ⟨rfl, rfl⟩
  · -- depth' ≤ D
    intro a
    rcases a with v | ⟨⟨e, he⟩, k⟩
    · exact hD v
    · have h1 := hlt e he
      have h2 := hD e.2
      have hk : k.1 < depth e.2 - depth e.1 - 1 := k.2
      dsimp only [depth']
      omega
  · -- E' a b → depth' b = depth' a + 1
    intro a b hab
    rcases hab with ⟨⟨e, he⟩, hstep, rfl, rfl⟩ |
                    ⟨⟨e, he⟩, k, hk0, rfl, rfl⟩ |
                    ⟨⟨e, he⟩, k₁, k₂, hk, rfl, rfl⟩ |
                    ⟨⟨e, he⟩, k, hklast, rfl, rfl⟩
    · exact hstep
    · dsimp only [depth']; omega
    · dsimp only [depth']; omega
    · have h1 := hlt e he
      have hkl : k.1 + 1 = depth e.2 - depth e.1 - 1 := hklast
      dsimp only [depth']
      omega
  · -- every original edge e ∈ E supplies val e.1 to emb e.2
    intro e he
    have h1 := hlt e he
    by_cases hstep : depth e.2 = depth e.1 + 1
    · refine ⟨Sum.inl e.1, Or.inl ⟨⟨e, he⟩, hstep, rfl, rfl⟩, rfl⟩
    · have hpos : 0 < depth e.2 - depth e.1 - 1 := by omega
      let klast : Fin (depth e.2 - depth e.1 - 1) :=
        ⟨depth e.2 - depth e.1 - 2, by omega⟩
      refine ⟨Sum.inr ⟨⟨e, he⟩, klast⟩, ?_, rfl⟩
      right; right; right
      refine ⟨⟨e, he⟩, klast, by dsimp only [klast]; omega, rfl, rfl⟩
  · -- every buffer gate has an incoming edge and copies its value
    intro b hbuf
    rcases b with v | ⟨e, k⟩
    · exact absurd rfl (hbuf v)
    · constructor
      · by_cases hk0 : k.1 = 0
        · refine ⟨Sum.inl e.1.1, Or.inr (Or.inl ⟨e, k, hk0, rfl, rfl⟩)⟩
        · let kprev : Fin (depth e.1.2 - depth e.1.1 - 1) := ⟨k.1 - 1, by omega⟩
          refine ⟨Sum.inr ⟨e, kprev⟩, Or.inr (Or.inr (Or.inl ⟨e, kprev, k, ?_, rfl, rfl⟩))⟩
          dsimp only [kprev]; omega
      · intro a hab
        rcases hab with ⟨_, _, _, hfalse⟩ |
                        ⟨e', k', _, rfl, heq⟩ |
                        ⟨e', k₁, k₂, _, rfl, heq⟩ |
                        ⟨_, _, _, hfalse⟩
        · exact absurd hfalse (by simp)
        · cases heq; rfl
        · cases heq; rfl
        · exact absurd hfalse (by simp)
  · -- card V' ≤ card V + E.card * D
    dsimp only [V']
    rw [Fintype.card_sum, Fintype.card_sigma]
    have hsum : ∑ e : {e // e ∈ E}, Fintype.card (Fin (depth e.1.2 - depth e.1.1 - 1)) ≤
        E.card * D := by
      calc ∑ e : {e // e ∈ E}, Fintype.card (Fin (depth e.1.2 - depth e.1.1 - 1))
          = ∑ e : {e // e ∈ E}, (depth e.1.2 - depth e.1.1 - 1) := by
            simp only [Fintype.card_fin]
        _ ≤ ∑ _e : {e // e ∈ E}, D := by
            refine Finset.sum_le_sum (fun e _ => ?_)
            have := hD e.1.2
            omega
        _ = Fintype.card {e // e ∈ E} * D := by
            rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ]
        _ = E.card * D := by
            rw [Fintype.card_coe]
    omega

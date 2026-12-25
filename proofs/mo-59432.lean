import OMAStatements.S_mo_59432
import Mathlib

open Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_59432.main := by
  intro A hA
  constructor
  · let m : ℤ := A.min' hA
    let M : ℤ := A.max' hA
    let S₁ : Finset ℤ := A.image (fun x => m + x)
    let S₂ : Finset ℤ := A.image (fun x => x + M)
    have hsub : S₁ ∪ S₂ ⊆ A + A := by
      intro z hz
      rcases Finset.mem_union.mp hz with h | h
      · rcases Finset.mem_image.mp h with ⟨x, hx, rfl⟩
        exact Finset.add_mem_add (Finset.min'_mem A hA) hx
      · rcases Finset.mem_image.mp h with ⟨x, hx, rfl⟩
        exact Finset.add_mem_add hx (Finset.max'_mem A hA)
    have hinter : S₁ ∩ S₂ ⊆ {m + M} := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨h1, h2⟩
      rcases Finset.mem_image.mp h1 with ⟨x, hx, hx_eq⟩
      rcases Finset.mem_image.mp h2 with ⟨y, hy, hy_eq⟩
      have hxm : m ≤ x := Finset.min'_le A x hx
      have hxM : x ≤ M := Finset.le_max' A x hx
      have hym : m ≤ y := Finset.min'_le A y hy
      have hyM : y ≤ M := Finset.le_max' A y hy
      have hz_eq : z = m + M := by omega
      simp [hz_eq]
    have hc1 : S₁.card = A.card := Finset.card_image_of_injective A (add_right_injective m)
    have hc2 : S₂.card = A.card := Finset.card_image_of_injective A (add_left_injective M)
    have hci : (S₁ ∩ S₂).card ≤ 1 := by
      calc (S₁ ∩ S₂).card ≤ ({m + M} : Finset ℤ).card := Finset.card_le_card hinter
      _ = 1 := Finset.card_singleton _
    have hu : (S₁ ∪ S₂).card + (S₁ ∩ S₂).card = S₁.card + S₂.card := Finset.card_union_add_card_inter S₁ S₂
    have hle : (S₁ ∪ S₂).card ≤ (A + A).card := Finset.card_le_card hsub
    omega
  · let P : Finset (ℤ × ℤ) := (A ×ˢ A).filter (fun p => p.1 ≤ p.2)
    have hsurj : A + A ⊆ P.image (fun p => p.1 + p.2) := by
      intro z hz
      rcases Finset.mem_add.mp hz with ⟨a, ha, b, hb, rfl⟩
      by_cases hab : a ≤ b
      · exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, le_of_not_ge hab⟩, add_comm b a⟩
    let D : Finset (ℤ × ℤ) := A.image (fun a => (a, a))
    have hD_sub : D ⊆ P := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, le_rfl⟩
    let Q : Finset (ℤ × ℤ) := (A ×ˢ A).filter (fun p => p.2 ≤ p.1)
    have hP_union_Q : P ∪ Q = A ×ˢ A := by
      ext ⟨a, b⟩
      simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        exact (le_total a b).imp (fun hab => ⟨h, hab⟩) (fun hba => ⟨h, hba⟩)
    have hP_inter_Q : P ∩ Q = D := by
      ext ⟨a, b⟩
      simp only [P, Q, D, Finset.mem_inter, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha, _⟩, hab⟩, ⟨_, hba⟩⟩
        exact ⟨a, ha, rfl, le_antisymm hab hba⟩
      · rintro ⟨x, hx, rfl, rfl⟩
        exact ⟨⟨⟨hx, hx⟩, le_rfl⟩, ⟨⟨hx, hx⟩, le_rfl⟩⟩
    have hPQ_card : P.card = Q.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro ⟨a, b⟩ hp
        simp only [P, Q, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · intro ⟨a, b⟩ hq
        refine ⟨(b, a), ?_, rfl⟩
        simp only [P, Q, Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
    have hD_card : D.card = A.card := Finset.card_image_of_injective A fun _ _ h => (Prod.mk.inj h).1
    have hsum : (P ∪ Q).card + (P ∩ Q).card = P.card + Q.card := Finset.card_union_add_card_inter P Q
    rw [hP_union_Q, hP_inter_Q, Finset.card_product, hD_card, ← hPQ_card] at hsum
    have hle1 : (A + A).card ≤ P.card :=
      (Finset.card_le_card hsurj).trans Finset.card_image_le
    nlinarith

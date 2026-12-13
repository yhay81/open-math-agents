import OMAStatements.S_mo_509532
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Range

open OMA.S_mo_509532

theorem OMA.solution : type_of% @OMA.S_mo_509532.main := by
  intro W hW
  have hex : ∀ n : ℕ, ∃ k : ℕ, k ∈ W n ∧ 2 * n < k := by
    intro n
    by_contra h
    push_neg at h
    exact hW n ((Finset.finite_toSet (Finset.range (2 * n + 1))).subset fun k hk => by
      simp only [Finset.mem_coe, Finset.mem_range]
      have := h k hk
      omega)
  choose b hbW hblt using hex
  refine ⟨(Set.range b)ᶜ, ?_, ?_⟩
  · intro hfin
    let N := hfin.toFinset.card
    have hsub : Finset.range (2 * N + 1) ⊆ hfin.toFinset ∪ (Finset.range N).image b := by
      intro x hx
      rw [Finset.mem_union]
      by_cases hxI : x ∈ (Set.range b)ᶜ
      · exact Or.inl (hfin.mem_toFinset.2 hxI)
      · right
        rw [Set.mem_compl_iff, not_not] at hxI
        rcases hxI with ⟨n, rfl⟩
        rw [Finset.mem_image]
        refine ⟨n, ?_, rfl⟩
        rw [Finset.mem_range] at hx ⊢
        have hbn := hblt n
        omega
    have hcard : (Finset.range (2 * N + 1)).card ≤
        (hfin.toFinset ∪ (Finset.range N).image b).card := Finset.card_le_card hsub
    have hunion : (hfin.toFinset ∪ (Finset.range N).image b).card ≤
        hfin.toFinset.card + ((Finset.range N).image b).card := Finset.card_union_le _ _
    have himg : ((Finset.range N).image b).card ≤ (Finset.range N).card := Finset.card_image_le
    rw [Finset.card_range] at hcard himg
    omega
  · intro n hsub
    have hmem : b n ∈ (Set.range b)ᶜ := hsub (hbW n)
    exact hmem ⟨n, rfl⟩

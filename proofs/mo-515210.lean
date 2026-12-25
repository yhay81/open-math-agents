import OMAStatements.S_mo_515210
import Mathlib

open OMA.S_mo_515210

theorem OMA.solution : type_of% @OMA.S_mo_515210.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B C _ _ _ f g hf _
    let π : (g.comp f).ker →+ g.ker :=
      { toFun := fun ⟨a, ha⟩ => ⟨f a, ha⟩
        map_zero' := Subtype.ext (map_zero f)
        map_add' := fun ⟨a, _⟩ ⟨b, _⟩ => Subtype.ext (map_add f a b) }
    have hsurj : Function.Surjective π := by
      rintro ⟨b, hb⟩
      obtain ⟨a, rfl⟩ := hf b
      exact ⟨⟨a, hb⟩, rfl⟩
    have hker_eq : Nat.card π.ker = Nat.card f.ker := by
      let e : π.ker ≃ f.ker :=
        { toFun := fun ⟨⟨a, _⟩, ha⟩ => ⟨a, congrArg Subtype.val ha⟩
          invFun := fun ⟨a, ha⟩ =>
            ⟨⟨a, by change g (f a) = 0; rw [ha, map_zero]⟩, Subtype.ext ha⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      exact Nat.card_congr e
    have hindex := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup π.ker
    have hquot : Nat.card ((g.comp f).ker ⧸ π.ker) = Nat.card g.ker := by
      exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hsurj).toEquiv
    rw [hindex, hquot, hker_eq, mul_comm]
  · intro A B _ _ d φ ψ hdual a ha
    have h := hdual a
    rw [show φ a = 0 from ha, map_zero] at h
    exact h.symm
  · intro d hd
    have : NeZero d := ⟨by omega⟩
    have h1 : Nat.card (ZMod d × ZMod d) = d ^ 2 := by
      rw [Nat.card_prod, Nat.card_zmod, sq]
    have h2 : Nat.card (ZMod d) = d := Nat.card_zmod d
    refine ⟨h1, h2, ?_⟩
    rintro ⟨e⟩
    have hcard := Nat.card_congr e.toEquiv
    rw [h1, h2] at hcard
    nlinarith
  · intro p hp
    let F := ZMod p
    let line : Option F → {L : Submodule F (F × F) // Module.finrank F L = 1} := fun o =>
      match o with
      | none =>
        ⟨Submodule.span F {((0 : F), (1 : F))}, by
          rw [finrank_span_singleton]
          intro h; exact one_ne_zero (congrArg Prod.snd h)⟩
      | some t =>
        ⟨Submodule.span F {((1 : F), t)}, by
          rw [finrank_span_singleton]
          intro h; exact one_ne_zero (congrArg Prod.fst h)⟩
    have hbij : Function.Bijective line := by
      constructor
      · intro o1 o2 h
        have hsub : (line o1).1 = (line o2).1 := congrArg Subtype.val h
        cases o1 with
        | none =>
          cases o2 with
          | none => rfl
          | some t =>
            have hmem : ((0 : F), (1 : F)) ∈ Submodule.span F {((1 : F), t)} := by
              change Submodule.span F {((0 : F), (1 : F))} = Submodule.span F {((1 : F), t)} at hsub
              rw [← hsub]; exact Submodule.subset_span (Set.mem_singleton _)
            rw [Submodule.mem_span_singleton] at hmem
            obtain ⟨c, hc⟩ := hmem
            have hc1 : c = 0 := by simpa using congrArg Prod.fst hc
            have hc2 : c * t = 1 := by simpa using congrArg Prod.snd hc
            rw [hc1, zero_mul] at hc2
            exact absurd hc2 zero_ne_one
        | some t1 =>
          cases o2 with
          | none =>
            have hmem : ((1 : F), t1) ∈ Submodule.span F {((0 : F), (1 : F))} := by
              change Submodule.span F {((1 : F), t1)} = Submodule.span F {((0 : F), (1 : F))} at hsub
              rw [← hsub]; exact Submodule.subset_span (Set.mem_singleton _)
            rw [Submodule.mem_span_singleton] at hmem
            obtain ⟨c, hc⟩ := hmem
            have hc1 : (0 : F) = 1 := by simpa using congrArg Prod.fst hc
            exact absurd hc1 zero_ne_one
          | some t2 =>
            have hmem : ((1 : F), t1) ∈ Submodule.span F {((1 : F), t2)} := by
              change Submodule.span F {((1 : F), t1)} = Submodule.span F {((1 : F), t2)} at hsub
              rw [← hsub]; exact Submodule.subset_span (Set.mem_singleton _)
            rw [Submodule.mem_span_singleton] at hmem
            obtain ⟨c, hc⟩ := hmem
            have hc1 : c = 1 := by simpa using congrArg Prod.fst hc
            have hc2 : c * t2 = t1 := by simpa using congrArg Prod.snd hc
            rw [hc1, one_mul] at hc2
            exact congrArg some hc2.symm
      · rintro ⟨L, hL⟩
        have hne_bot : L ≠ ⊥ := by
          intro hbot
          rw [hbot, finrank_bot] at hL
          exact zero_ne_one hL
        obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
        have hspan_eq : Submodule.span F {v} = L := by
          apply Submodule.eq_of_le_of_finrank_eq
          · rw [Submodule.span_singleton_le_iff_mem]; exact hvL
          · rw [finrank_span_singleton hv0, hL]
        by_cases h1 : v.1 = 0
        · have h2 : v.2 ≠ 0 := fun h2 => hv0 (Prod.ext h1 h2)
          refine ⟨none, Subtype.ext ?_⟩
          change Submodule.span F {((0 : F), (1 : F))} = L
          rw [← hspan_eq]
          apply le_antisymm
          · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
            exact ⟨v.2⁻¹, Prod.ext (by simp [h1]) (by simp [inv_mul_cancel₀ h2])⟩
          · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
            exact ⟨v.2, Prod.ext (by simp [h1]) (by simp)⟩
        · have hv1 : v.1 ≠ 0 := h1
          refine ⟨some (v.1⁻¹ * v.2), Subtype.ext ?_⟩
          change Submodule.span F {((1 : F), v.1⁻¹ * v.2)} = L
          rw [← hspan_eq]
          apply le_antisymm
          · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
            refine ⟨v.1⁻¹, Prod.ext ?_ ?_⟩
            · change (v.1 : ZMod p)⁻¹ * (v.1 : ZMod p) = 1
              exact @inv_mul_cancel₀ (ZMod p) _ (v.1 : ZMod p) hv1
            · simp
          · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
            refine ⟨v.1, Prod.ext ?_ ?_⟩
            · simp
            · change (v.1 : ZMod p) * ((v.1 : ZMod p)⁻¹ * (v.2 : ZMod p)) = (v.2 : ZMod p)
              exact @mul_inv_cancel_left₀ (ZMod p) _ (v.1 : ZMod p) hv1 (v.2 : ZMod p)
    rw [← Nat.card_congr (Equiv.ofBijective line hbij), Nat.card_eq_fintype_card,
      Fintype.card_option, ZMod.card]

import OMAStatements.S_mo_393440
import Mathlib

open OMA.S_mo_393440 in
theorem OMA.solution : type_of% @OMA.S_mo_393440.main := by
  have hle_pow : ∀ m n : ℕ, best m n ≤ 2 ^ m := fun m n => by
    unfold best
    refine Finset.sup_le fun s _ => ?_
    calc (subsets s).card ≤ (Finset.univ : Finset (Finset (Fin m))).card := Finset.card_le_univ _
      _ = 2 ^ m := by simp
  have hle_int : ∀ m n : ℕ, best m n ≤ 1 + n * (n + 1) / 2 := fun m n => by
    unfold best
    refine Finset.sup_le fun s _ => ?_
    unfold subsets
    let strict := (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p => p.1 < p.2
    let f : ℕ × ℕ → Finset (Fin m) := fun p =>
      Finset.univ.filter fun a : Fin m => ∃ k : Fin n, p.1 ≤ k.val ∧ k.val < p.2 ∧ s k = a
    have hsub : ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p => p.1 ≤ p.2).image f ⊆
        insert ∅ (strict.image f) := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨p, hp, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      by_cases hlt : p.1 < p.2
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp.1.1,
            Finset.mem_range.mpr hp.1.2⟩, hlt⟩, rfl⟩)
      · have heq : p.1 = p.2 := by omega
        have hempty : f p = ∅ := by
          ext a
          simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨k, h1, h2, _⟩; omega
        rw [hempty]
        exact Finset.mem_insert_self _ _
    have hcard_strict : strict.card = n * (n + 1) / 2 := by
      have htri : ∀ k : ℕ, ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter fun p => p.1 < p.2).card =
          k * (k + 1) / 2 := by
        intro k
        induction k with
        | zero => decide
        | succ k ih =>
          have hstep : ((Finset.range (k + 2) ×ˢ Finset.range (k + 2)).filter fun p => p.1 < p.2).card =
              ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter fun p => p.1 < p.2).card + (k + 1) := by
            have hpart : ((Finset.range (k + 2) ×ˢ Finset.range (k + 2)).filter fun p => p.1 < p.2) =
                ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter fun p => p.1 < p.2) ∪
                ((Finset.range (k + 1)).image fun i => (i, k + 1)) := by
              ext ⟨a, b⟩
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
                Finset.mem_image, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨ha, hb⟩, hlt⟩
                by_cases hb' : b < k + 1
                · left; exact ⟨⟨by omega, hb'⟩, hlt⟩
                · right; exact ⟨a, by omega, rfl, by omega⟩
              · rintro (⟨⟨ha, hb⟩, hlt⟩ | ⟨i, hi, rfl, rfl⟩)
                · exact ⟨⟨by omega, by omega⟩, hlt⟩
                · exact ⟨⟨by omega, by omega⟩, hi⟩
            have hdisj : Disjoint
                ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter fun p => p.1 < p.2)
                ((Finset.range (k + 1)).image fun i => (i, k + 1)) := by
              rw [Finset.disjoint_left]
              rintro ⟨a, b⟩ h1 h2
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1
              rcases Finset.mem_image.mp h2 with ⟨i, _, heq⟩
              have hb : b = k + 1 := (Prod.mk.inj heq).2.symm
              omega
            rw [hpart, Finset.card_union_of_disjoint hdisj,
              Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1), Finset.card_range]
          change ((Finset.range (k + 2) ×ˢ Finset.range (k + 2)).filter fun p => p.1 < p.2).card =
            (k + 1) * (k + 2) / 2
          rw [hstep, ih]
          have hd : 2 ∣ k * (k + 1) := by
            rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨t * (2 * t + 1), by ring⟩
            · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
          have hd' : 2 ∣ (k + 1) * (k + 2) := by
            rcases Nat.even_or_odd (k + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
            · exact ⟨t * (k + 2), by rw [ht]; ring⟩
            · exact ⟨(k + 1) * (t + 1), by rw [show k + 2 = 2 * (t + 1) by omega]; ring⟩
          have : 2 * (k * (k + 1) / 2 + (k + 1)) = 2 * ((k + 1) * (k + 2) / 2) := by
            rw [Nat.mul_add, Nat.mul_div_cancel' hd, Nat.mul_div_cancel' hd']; ring
          omega
      exact htri n
    calc (((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p => p.1 ≤ p.2).image f).card
        ≤ (insert ∅ (strict.image f)).card := Finset.card_le_card hsub
      _ ≤ (strict.image f).card + 1 := Finset.card_insert_le _ _
      _ ≤ strict.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = 1 + n * (n + 1) / 2 := by rw [hcard_strict]; omega
  have hwit : ∀ {m n : ℕ} (s : Fin n → Fin m) (B : ℕ),
      (∀ a : Fin m, ∃ k : Fin n, s k = a) → (subsets s).card = B → B ≤ best m n := by
    intro m n s B hsurj hcard
    unfold best
    rw [← hcard]
    exact Finset.le_sup (f := fun s => (subsets s).card)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsurj⟩)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact le_antisymm (hle_pow 1 1) (hwit (fun _ => 0) 2 (by decide) (by decide))
  · exact le_antisymm (hle_pow 1 2) (hwit (fun _ => 0) 2 (by decide) (by decide))
  · exact le_antisymm (hle_pow 1 3) (hwit (fun _ => 0) 2 (by decide) (by decide))
  · exact le_antisymm (hle_pow 1 4) (hwit (fun _ => 0) 2 (by decide) (by decide))
  · exact le_antisymm (hle_pow 2 2) (hwit ![0, 1] 4 (by decide) (by decide))
  · exact le_antisymm (hle_pow 2 3) (hwit ![0, 1, 0] 4 (by decide) (by decide))
  · exact le_antisymm (hle_pow 2 4) (hwit ![0, 1, 0, 0] 4 (by decide) (by decide))
  · exact le_antisymm (by have := hle_int 3 3; omega) (hwit ![0, 1, 2] 7 (by decide) (by decide))
  · exact le_antisymm (hle_pow 3 4) (hwit ![0, 1, 2, 0] 8 (by decide) (by decide))
  · exact le_antisymm (by have := hle_int 4 4; omega) (hwit ![0, 1, 2, 3] 11 (by decide) (by decide))

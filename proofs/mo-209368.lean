import OMAStatements.S_mo_209368
import Mathlib

open OMA.S_mo_209368 in
theorem OMA.solution : type_of% @OMA.S_mo_209368.main := by
  intro n hn1 _hn7
  by_cases hn2 : n = 1
  · subst hn2
    simp [preserved]
  have hn_ge2 : 2 ≤ n := by omega
  have hpair_card : ∀ a b c d : Fin n, a ≠ b → c ≠ d →
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => σ a = c ∧ σ b = d)).card =
        Nat.factorial (n - 2) := by
    intro a b c d hab hcd
    let S : Finset (Fin n) := (Finset.univ.erase a).erase b
    have hS_card : S.card = n - 2 := by
      simp only [S, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      omega
    let σ₁ : Equiv.Perm (Fin n) := Equiv.swap a c
    let σ₀ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ b) d * σ₁
    have hσ₀a : σ₀ a = c := by
      have hne1 : σ₁ a ≠ σ₁ b := σ₁.injective.ne hab
      have hσ₁a : σ₁ a = c := Equiv.swap_apply_left a c
      rw [hσ₁a] at hne1
      simp [σ₀, Equiv.Perm.mul_apply, hσ₁a, Equiv.swap_apply_of_ne_of_ne hne1 hcd]
    have hσ₀b : σ₀ b = d := by
      simp [σ₀, Equiv.Perm.mul_apply]
    let e : {σ : Equiv.Perm (Fin n) // σ a = c ∧ σ b = d} ≃ Equiv.Perm {x : Fin n // x ∈ S} :=
      { toFun := fun ⟨σ, hσa, hσb⟩ =>
          let τ : Equiv.Perm (Fin n) := σ₀⁻¹ * σ
          have hτa : τ a = a := by simp [τ, Equiv.Perm.mul_apply, hσa, ← hσ₀a]
          have hτb : τ b = b := by simp [τ, Equiv.Perm.mul_apply, hσb, ← hσ₀b]
          have hmem : ∀ x : Fin n, τ x ∈ S ↔ x ∈ S := fun x => by
            simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]
            constructor <;> rintro ⟨hb, ha⟩
            · exact ⟨fun h => hb (by rw [h, hτb]), fun h => ha (by rw [h, hτa])⟩
            · exact ⟨fun h => hb (τ.injective (by rw [h, hτb])), fun h => ha (τ.injective (by rw [h, hτa]))⟩
          { toFun := fun ⟨x, hx⟩ => ⟨τ x, (hmem x).mpr hx⟩
            invFun := fun ⟨x, hx⟩ => ⟨τ⁻¹ x, (hmem (τ⁻¹ x)).mp (by simpa using hx)⟩
            left_inv := fun ⟨x, _⟩ => Subtype.ext (by simp)
            right_inv := fun ⟨x, _⟩ => Subtype.ext (by simp) }
        invFun := fun ρ =>
          let τ : Equiv.Perm (Fin n) :=
            { toFun := fun x => if hx : x ∈ S then (ρ ⟨x, hx⟩).val else x
              invFun := fun x => if hx : x ∈ S then (ρ.symm ⟨x, hx⟩).val else x
              left_inv := fun x => by
                by_cases hx : x ∈ S
                · simp [hx, (ρ ⟨x, hx⟩).property]
                · simp [hx]
              right_inv := fun x => by
                by_cases hx : x ∈ S
                · simp [hx, (ρ.symm ⟨x, hx⟩).property]
                · simp [hx] }
          ⟨σ₀ * τ, by
            have haS : a ∉ S := by simp [S]
            have hbS : b ∉ S := by simp [S]
            exact ⟨by simp [τ, haS, hσ₀a], by simp [τ, hbS, hσ₀b]⟩⟩
        left_inv := fun ⟨σ, hσa, hσb⟩ => Subtype.ext <| Equiv.ext fun x => by
          by_cases hx : x ∈ S
          · simp [hx]
          · simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, not_and_or, not_not] at hx
            rcases hx with rfl | rfl
            · dsimp only
              have hxS : x ∉ S := by simp [S]
              simp [hxS, hσ₀b, hσb]
            · dsimp only
              have hxS : x ∉ S := by simp [S]
              simp [hxS, hσ₀a, hσa]
        right_inv := fun ρ => Equiv.ext fun ⟨x, hx⟩ => Subtype.ext <| by
          simp [hx] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_perm, Fintype.card_coe, hS_card]
  have hpres_eq : ∀ σ : Equiv.Perm (Fin n),
      preserved σ = ∑ i : Fin (n - 1), ∑ j : Fin (n - 1),
        ((if σ ⟨i.val, by omega⟩ = ⟨j.val, by omega⟩ ∧ σ ⟨i.val + 1, by omega⟩ = ⟨j.val + 1, by omega⟩ then 1 else 0) +
         (if σ ⟨i.val, by omega⟩ = ⟨j.val + 1, by omega⟩ ∧ σ ⟨i.val + 1, by omega⟩ = ⟨j.val, by omega⟩ then 1 else 0)) := by
    intro σ
    unfold preserved
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    let emb : Fin (n - 1) → Fin n × Fin n := fun i => (⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)
    let g : Fin n × Fin n → ℕ := fun p =>
      if p.1.val + 1 = p.2.val ∧ ((σ p.1).val + 1 = (σ p.2).val ∨ (σ p.2).val + 1 = (σ p.1).val) then 1 else 0
    have hinj : Function.Injective emb := fun i₁ i₂ h => Fin.ext (congr_arg (fun p => p.1.val) h)
    have hrestrict : (∑ p : Fin n × Fin n, g p) = ∑ i : Fin (n - 1), g (emb i) := by
      symm
      rw [← Finset.sum_image (f := g) (fun x _ y _ h => hinj h)]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro p _ hp
      have hne : p.1.val + 1 ≠ p.2.val := fun h => hp (Finset.mem_image.mpr
        ⟨⟨p.1.val, by omega⟩, Finset.mem_univ _, Prod.ext (Fin.ext rfl) (Fin.ext h)⟩)
      simp [g, hne]
    change (∑ p : Fin n × Fin n, g p) = _
    rw [hrestrict]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [g, emb]
    simp only [true_and]
    let u : Fin n := σ ⟨i.val, by omega⟩
    let v : Fin n := σ ⟨i.val + 1, by omega⟩
    change (if u.val + 1 = v.val ∨ v.val + 1 = u.val then 1 else 0) =
      ∑ j : Fin (n - 1),
        ((if u = ⟨j.val, by omega⟩ ∧ v = ⟨j.val + 1, by omega⟩ then 1 else 0) +
         (if u = ⟨j.val + 1, by omega⟩ ∧ v = ⟨j.val, by omega⟩ then 1 else 0))
    by_cases h1 : u.val + 1 = v.val
    · rw [if_pos (Or.inl h1)]
      symm
      let j0 : Fin (n - 1) := ⟨u.val, by omega⟩
      rw [Finset.sum_eq_single j0]
      · have hA : u = ⟨j0.val, by omega⟩ := Fin.ext rfl
        have hB : v = ⟨j0.val + 1, by omega⟩ := Fin.ext h1.symm
        have hC : ¬ (u = ⟨j0.val + 1, by omega⟩) := fun h => by
          have := congr_arg Fin.val h; dsimp only at this; omega
        simp [hA, hB, hC]
      · intro j _ hj
        have hA : ¬ (u = ⟨j.val, by omega⟩) := fun h => hj (Fin.ext (congr_arg Fin.val h).symm)
        have hC : ¬ (u = ⟨j.val + 1, by omega⟩ ∧ v = ⟨j.val, by omega⟩) := fun ⟨hc1, hc2⟩ => by
          have e1 := congr_arg Fin.val hc1; have e2 := congr_arg Fin.val hc2
          dsimp only at e1 e2; omega
        simp [hA, hC]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases h2 : v.val + 1 = u.val
      · rw [if_pos (Or.inr h2)]
        symm
        let j0 : Fin (n - 1) := ⟨v.val, by omega⟩
        rw [Finset.sum_eq_single j0]
        · have hA : u = ⟨j0.val + 1, by omega⟩ := Fin.ext h2.symm
          have hB : v = ⟨j0.val, by omega⟩ := Fin.ext rfl
          have hC : ¬ (u = ⟨j0.val, by omega⟩) := fun h => by
            have := congr_arg Fin.val h; dsimp only at this; omega
          simp [hA, hB, hC]
        · intro j _ hj
          have hA : ¬ (v = ⟨j.val, by omega⟩) := fun h => hj (Fin.ext (congr_arg Fin.val h).symm)
          have hC : ¬ (u = ⟨j.val, by omega⟩ ∧ v = ⟨j.val + 1, by omega⟩) := fun ⟨hc1, hc2⟩ => by
            have e1 := congr_arg Fin.val hc1; have e2 := congr_arg Fin.val hc2
            dsimp only at e1 e2; omega
          simp [hA, hC]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg (by tauto)]
        symm
        apply Finset.sum_eq_zero
        intro j _
        have hA : ¬ (u = ⟨j.val, by omega⟩ ∧ v = ⟨j.val + 1, by omega⟩) := fun ⟨hc1, hc2⟩ =>
          h1 (by have e1 := congr_arg Fin.val hc1; have e2 := congr_arg Fin.val hc2; dsimp only at e1 e2; omega)
        have hB : ¬ (u = ⟨j.val + 1, by omega⟩ ∧ v = ⟨j.val, by omega⟩) := fun ⟨hc1, hc2⟩ =>
          h2 (by have e1 := congr_arg Fin.val hc1; have e2 := congr_arg Fin.val hc2; dsimp only at e1 e2; omega)
        simp [hA, hB]
  simp_rw [hpres_eq]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin (n - 1),
      ∑ σ : Equiv.Perm (Fin n), ∑ j : Fin (n - 1),
        ((if σ ⟨i.val, by omega⟩ = ⟨j.val, by omega⟩ ∧ σ ⟨i.val + 1, by omega⟩ = ⟨j.val + 1, by omega⟩ then 1 else 0) +
         (if σ ⟨i.val, by omega⟩ = ⟨j.val + 1, by omega⟩ ∧ σ ⟨i.val + 1, by omega⟩ = ⟨j.val, by omega⟩ then 1 else 0)) =
      (n - 1) * (2 * Nat.factorial (n - 2)) := by
    intro i
    rw [Finset.sum_comm]
    calc ∑ j : Fin (n - 1), ∑ σ : Equiv.Perm (Fin n),
          ((if σ ⟨i.val, by omega⟩ = ⟨j.val, by omega⟩ ∧ σ ⟨i.val + 1, by omega⟩ = ⟨j.val + 1, by omega⟩ then 1 else 0) +
           (if σ ⟨i.val, by omega⟩ = ⟨j.val + 1, by omega⟩ ∧ σ ⟨i.val + 1, by omega⟩ = ⟨j.val, by omega⟩ then 1 else 0))
        = ∑ j : Fin (n - 1), (Nat.factorial (n - 2) + Nat.factorial (n - 2)) := by
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.sum_add_distrib]
          have h1 := hpair_card ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩
            (fun h => by have := congr_arg Fin.val h; dsimp only at this; omega)
            (fun h => by have := congr_arg Fin.val h; dsimp only at this; omega)
          have h2 := hpair_card ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ ⟨j.val, by omega⟩
            (fun h => by have := congr_arg Fin.val h; dsimp only at this; omega)
            (fun h => by have := congr_arg Fin.val h; dsimp only at this; omega)
          simp only [Finset.sum_boole, Nat.cast_id]
          rw [h1, h2]
      _ = (n - 1) * (2 * Nat.factorial (n - 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hfac : (n - 1) * Nat.factorial (n - 2) = Nat.factorial (n - 1) := by
    have : n - 1 = (n - 2) + 1 := by omega
    rw [this, Nat.factorial_succ]
  calc (n - 1) * ((n - 1) * (2 * Nat.factorial (n - 2)))
      = 2 * (n - 1) * ((n - 1) * Nat.factorial (n - 2)) := by ring
    _ = 2 * (n - 1) * Nat.factorial (n - 1) := by rw [hfac]

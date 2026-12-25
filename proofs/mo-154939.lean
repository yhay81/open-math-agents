import OMAStatements.S_mo_154939
import Mathlib

open OMA.S_mo_154939 in
theorem OMA.solution : type_of% @OMA.S_mo_154939.main := by
  constructor
  · intro k hk σ c₁ c₂ hσ hc₁ hc₂ heq
    have hsign_prod : Equiv.Perm.sign (c₁ * c₂) = Equiv.Perm.sign σ := congr_arg Equiv.Perm.sign heq
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_of_cycleType c₁, Equiv.Perm.sign_of_cycleType c₂,
      Equiv.Perm.sign_of_cycleType σ, hc₁, hc₂, hσ] at hsign_prod
    simp only [Multiset.sum_singleton, Multiset.card_singleton, Multiset.sum_replicate,
      Multiset.card_replicate, smul_eq_mul] at hsign_prod
    rw [← pow_add] at hsign_prod
    have hev : Even (2 * k + 1 + (2 * k + 1)) := ⟨2 * k + 1, by ring⟩
    have hod : Odd (k * 2 + k) := by rcases hk with ⟨t, rfl⟩; exact ⟨3 * t + 1, by ring⟩
    rw [hev.neg_one_pow, hod.neg_one_pow] at hsign_prod
    norm_num at hsign_prod
  · -- Exactly the 6 4-cycles in S_4 have cycleType = {4}: prove via no fixed points and σ^2 ≠ 1
    let C4 : Finset (Equiv.Perm (Fin 4)) :=
      Finset.univ.filter fun σ => (∀ i : Fin 4, σ i ≠ i) ∧ (σ * σ ≠ 1)
    have hcyc_iff : ∀ σ : Equiv.Perm (Fin 4), σ.cycleType = {4} ↔ σ ∈ C4 := by
      intro σ
      constructor
      · intro hct
        have hlen : σ.support.card = 4 := by
          rw [← Equiv.Perm.sum_cycleType, hct]; simp
        have hsup : σ.support = Finset.univ :=
          Finset.eq_univ_of_card σ.support (by simpa using hlen)
        have hnf : ∀ i : Fin 4, σ i ≠ i := fun i =>
          Equiv.Perm.mem_support.mp (by rw [hsup]; exact Finset.mem_univ i)
        have hord : orderOf σ = 4 := by
          rw [← Equiv.Perm.lcm_cycleType, hct]; simp
        have hsq : σ * σ ≠ 1 := by
          intro h1
          have hdvd : orderOf σ ∣ 2 := orderOf_dvd_of_pow_eq_one (by simpa [pow_two] using h1)
          rw [hord] at hdvd; norm_num at hdvd
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnf, hsq⟩
      · intro hmem
        rcases (Finset.mem_filter.mp hmem).2 with ⟨hnf, hsq⟩
        have hsup : σ.support = Finset.univ := by
          ext i; simp [Equiv.Perm.mem_support, hnf i]
        have hsum : σ.cycleType.sum = 4 := by
          rw [Equiv.Perm.sum_cycleType, hsup]; simp
        have hge2 : ∀ m ∈ σ.cycleType, 2 ≤ m := fun m hm => Equiv.Perm.two_le_of_mem_cycleType hm
        by_contra hne
        have h22 : σ.cycleType = {2, 2} := by
          have hcard : 2 ≤ σ.cycleType.card := by
            by_contra hlt
            have hle1 : σ.cycleType.card ≤ 1 := by omega
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with hc0 | hc1
            · rw [Multiset.card_eq_zero.mp hc0] at hsum; simp at hsum
            · rcases Multiset.card_eq_one.mp hc1 with ⟨a, ha⟩
              rw [ha] at hsum; simp at hsum; rw [ha, hsum] at hne; exact hne rfl
          -- Sum = 4, card >= 2, all entries >= 2 forces {2, 2}
          have hsum_ge : 2 * σ.cycleType.card ≤ σ.cycleType.sum := by
            have := Multiset.card_nsmul_le_sum hge2
            simpa [smul_eq_mul, mul_comm] using this
          have hcard2 : σ.cycleType.card = 2 := by omega
          rcases Multiset.card_eq_two.mp hcard2 with ⟨a, b, hab⟩
          rw [hab] at hsum hge2
          have ha2 := hge2 a (by simp)
          have hb2 := hge2 b (by simp)
          simp at hsum
          have ha : a = 2 := by omega
          have hb : b = 2 := by omega
          rw [hab, ha, hb]
        have hord : orderOf σ = 2 := by
          rw [← Equiv.Perm.lcm_cycleType, h22]; simp
        have : σ * σ = 1 := by
          have := pow_orderOf_eq_one σ
          rw [hord, pow_two] at this; exact this
        exact hsq this
    have hfilt : (Finset.univ.filter fun p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) =>
        p.1.cycleType = {4} ∧ p.2.cycleType = {4} ∧ p.1 * p.2 = Equiv.swap 0 1 * Equiv.swap 2 3) =
      (C4 ×ˢ C4).filter fun p => p.1 * p.2 = Equiv.swap 0 1 * Equiv.swap 2 3 := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, hcyc_iff]
      tauto
    rw [hfilt]
    decide

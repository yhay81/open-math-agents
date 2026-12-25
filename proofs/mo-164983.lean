import OMAStatements.S_mo_164983
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_164983.main := by
  intro G _ _ h
  refine ⟨?_, ?_⟩
  · by_cases hexp : ∀ g : G, g ^ 2 = 1
    · right
      refine ⟨h, ?_⟩
      apply Nat.dvd_antisymm
      · exact Monoid.exponent_dvd_of_forall_pow_eq_one hexp
      · haveI : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨g, hg⟩ := exists_ne (1 : G)
        have hord : orderOf g = 2 := by
          have hdvd : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one (hexp g)
          rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
          · exfalso; exact hg (orderOf_eq_one_iff.mp h1)
          · exact h2
        rw [← hord]
        exact Monoid.order_dvd_exponent g
    · left
      push Not at hexp
      obtain ⟨g, hg⟩ := hexp
      have hdvd : orderOf g ∣ 4 := by
        rw [← h]; exact orderOf_dvd_natCard g
      have hne1 : orderOf g ≠ 1 := fun h1 => hg (by rw [orderOf_eq_one_iff.mp h1, one_pow])
      have hne2 : orderOf g ≠ 2 := fun h2 => hg (by rw [← h2]; exact pow_orderOf_eq_one g)
      have hord : orderOf g = 4 := by
        have hpos : 0 < orderOf g := Nat.pos_of_dvd_of_pos hdvd (by decide)
        have hle : orderOf g ≤ 4 := Nat.le_of_dvd (by decide) hdvd
        interval_cases ho : orderOf g <;> omega
      exact isCyclic_of_orderOf_eq_card g (hord.trans h.symm)
  · rintro ⟨hcyc, hklein⟩
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    have hord : orderOf g = 4 := by
      have := orderOf_eq_card_of_forall_mem_zpowers hg
      exact this.trans hklein.card_four
    have hdvd : 4 ∣ 2 := by
      rw [← hord, ← hklein.exponent_two]
      exact Monoid.order_dvd_exponent g
    norm_num at hdvd

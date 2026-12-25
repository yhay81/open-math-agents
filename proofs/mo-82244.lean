import OMAStatements.S_mo_82244
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_82244.main := by
  constructor
  · intro n hn
    by_contra hnp
    have hn_ge2 : 2 ≤ n := by
      rcases n with _ | _ | n
      · norm_num at hn
      · norm_num at hn
      · omega
    obtain ⟨a, ha_dvd, ha_ne1, ha_nen⟩ := (Nat.not_prime_iff_exists_dvd_lt hn_ge2).1 hnp
    have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd (by omega)
    have ha_ge2 : 2 ≤ a := by omega
    obtain ⟨b, hb⟩ := ha_dvd
    have hdvd : 2 ^ a - 1 ∣ 2 ^ n - 1 := by
      rw [hb]
      have hgeom : ∀ k : ℕ, 2 ^ a - 1 ∣ (2 ^ a) ^ k - 1 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ']
          have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by norm_num)
          have h2 : 1 ≤ (2 ^ a) ^ k := Nat.one_le_pow _ _ (by omega)
          have heq : 2 ^ a * (2 ^ a) ^ k - 1 =
              (2 ^ a - 1) * (2 ^ a) ^ k + ((2 ^ a) ^ k - 1) := by
            have hmul : 1 ≤ 2 ^ a * (2 ^ a) ^ k := Nat.mul_le_mul h1 h2
            zify [h1, h2, hmul]; ring
          rw [heq]
          exact dvd_add (dvd_mul_right _ _) ih
      simpa [pow_mul] using hgeom b
    have hgt1 : 1 < 2 ^ a - 1 := by
      have : 4 ≤ 2 ^ a := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha_ge2
      omega
    have hlt : 2 ^ a - 1 < 2 ^ n - 1 := by
      have : 2 ^ a < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) ha_nen
      omega
    rcases hn.eq_one_or_self_of_dvd _ hdvd with h1 | hs <;> omega
  · intro p q hp hp2 hq hdvd
    haveI : Fact q.Prime := ⟨hq⟩
    have hq_ne2 : q ≠ 2 := by
      rintro rfl
      have hpos : 2 ≤ 2 ^ p := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp.pos
      have hmod : (2 ^ p - 1) % 2 = 1 := by
        have h2 : 2 ∣ 2 ^ p := dvd_pow_self 2 hp.ne_zero
        omega
      omega
    have hpow : (2 : ZMod q) ^ p = 1 := by
      have h0 : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
      have h1 : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by norm_num)
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
      exact sub_eq_zero.1 h0
    have h2ne1 : (2 : ZMod q) ≠ 1 := by
      intro h
      have hsub : ((1 : ℕ) : ZMod q) = 0 := by
        have := congrArg (fun x : ZMod q => x - 1) h
        norm_num at this
      have := (ZMod.natCast_eq_zero_iff 1 q).1 hsub
      exact hq.ne_one (Nat.dvd_one.1 this)
    have hord : orderOf (2 : ZMod q) = p := by
      have hd : orderOf (2 : ZMod q) ∣ p := orderOf_dvd_of_pow_eq_one hpow
      rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp_eq
      · exact absurd (orderOf_eq_one_iff.1 h1) h2ne1
      · exact hp_eq
    have h2ne0 : (2 : ZMod q) ≠ 0 := by
      intro h
      have := (ZMod.natCast_eq_zero_iff 2 q).1 (by simpa using h)
      have := Nat.le_of_dvd (by norm_num) this
      have := hq.two_le
      omega
    have hfermat : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne0
    have hp_dvd : p ∣ q - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hfermat
    have hq_odd : Odd q := hq.odd_of_ne_two hq_ne2
    have h2_dvd : 2 ∣ q - 1 := by
      obtain ⟨k, hk⟩ := hq_odd; exact ⟨k, by omega⟩
    have h2p_dvd : 2 * p ∣ q - 1 :=
      ((Nat.coprime_two_left.2 (hp.odd_of_ne_two hp2))).mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd
    refine ⟨?_, ?_⟩
    · obtain ⟨t, ht⟩ := h2p_dvd
      have hgt : 1 < q := hq.one_lt
      have ht_pos : 1 ≤ t := by
        by_contra h0
        have : t = 0 := by omega
        subst this; omega
      have hq_eq : q = 2 * p * t + 1 := by omega
      rw [hq_eq]
      have hlt : 1 < 2 * p := by have := hp.two_le; omega
      rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hlt]
    · have hp_odd : Odd p := hp.odd_of_ne_two hp2
      obtain ⟨m, hm⟩ := hp_odd
      have hsq : IsSquare (2 : ZMod q) := by
        refine ⟨(2 : ZMod q) ^ (m + 1), ?_⟩
        rw [← sq, ← pow_mul, show (m + 1) * 2 = p + 1 by omega, pow_succ, hpow, one_mul]
      have h8 := (ZMod.exists_sq_eq_two_iff hq_ne2).1 hsq
      rcases h8 with h1 | h7
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)

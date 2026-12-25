import OMAStatements.S_mo_410435

theorem OMA.solution : type_of% @OMA.S_mo_410435.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A _ _ p
    constructor
    · rintro ⟨hp, x, hx, hpx⟩
      refine ⟨hp, ?_⟩
      have hord : addOrderOf x = p := @addOrderOf_eq_prime A _ x p ⟨hp⟩ hpx hx
      rw [← hord]
      exact addOrderOf_dvd_card
    · rintro ⟨hp, hdvd⟩
      refine ⟨hp, ?_⟩
      have : p ∣ Nat.card A := by rwa [Nat.card_eq_fintype_card]
      obtain ⟨x, hx⟩ := @exists_prime_addOrderOf_dvd_card' A _ _ p ⟨hp⟩ this
      exact ⟨x, fun h0 => hp.ne_one (by simpa [h0] using hx.symm), by rw [← hx]; exact addOrderOf_nsmul_eq_zero x⟩
  · intro A B _ _
    ext p
    simp only [OMA.S_mo_410435.torsionPrimes, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hp, ⟨a, b⟩, hab, hpow⟩
      simp only [Prod.smul_mk, Prod.mk_eq_zero] at hpow
      by_cases ha : a = 0
      · right; refine ⟨hp, b, fun hb => hab (by simp [ha, hb]), hpow.2⟩
      · left; exact ⟨hp, a, ha, hpow.1⟩
    · rintro (⟨hp, a, ha, hpa⟩ | ⟨hp, b, hb, hpb⟩)
      · exact ⟨hp, (a, 0), fun h => ha (congrArg Prod.fst h), by simp [hpa]⟩
      · exact ⟨hp, (0, b), fun h => hb (congrArg Prod.snd h), by simp [hpb]⟩
  · intro A B _ _ f hf p
    rintro ⟨hp, x, hx, hpx⟩
    refine ⟨hp, f x, fun h => hx (hf (by simpa using h)), by rw [← map_nsmul, hpx, map_zero]⟩
  · ext p
    simp only [OMA.S_mo_410435.infTorsionPrimes, Set.mem_ofPred_eq]
    constructor
    · exact And.left
    · intro hp
      refine ⟨hp, ?_⟩
      refine Set.infinite_of_forall_exists_gt fun N => ?_
      let d := max p (N + 1)
      refine ⟨d, ?_, by omega⟩
      have hdvd : p ∣ d.factorial := Nat.dvd_factorial hp.pos (le_max_left _ _)
      have hne0 : d.factorial ≠ 0 := Nat.factorial_ne_zero d
      let x : ZMod d.factorial := ((d.factorial / p : ℕ) : ZMod d.factorial)
      refine ⟨x, ?_, ?_⟩
      · intro hx
        rw [ZMod.natCast_eq_zero_iff] at hx
        have hpos : 0 < d.factorial / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hdvd) hp.pos
        have hle := Nat.le_of_dvd hpos hx
        have hlt : d.factorial / p < d.factorial := Nat.div_lt_self (Nat.pos_of_ne_zero hne0) hp.one_lt
        omega
      · rw [nsmul_eq_mul]
        show (p : ZMod d.factorial) * ((d.factorial / p : ℕ) : ZMod d.factorial) = 0
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd, ZMod.natCast_self]
  · intro m hm
    ext p
    simp only [OMA.S_mo_410435.infTorsionPrimes, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hp, hinf⟩
      obtain ⟨_, x, hx, hpx⟩ := hinf.nonempty
      refine ⟨hp, ?_⟩
      have : NeZero m := ⟨hm.ne'⟩
      have hord : addOrderOf x = p := @addOrderOf_eq_prime (ZMod m) _ x p ⟨hp⟩ hpx hx
      rw [← hord]
      have := addOrderOf_dvd_card (x := x)
      simpa [ZMod.card] using this
    · rintro ⟨hp, hdvd⟩
      refine ⟨hp, ?_⟩
      have hpos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hdvd) hp.pos
      have hx_ex : ∃ x : ZMod m, x ≠ 0 ∧ p • x = 0 := by
        refine ⟨((m / p : ℕ) : ZMod m), ?_, ?_⟩
        · intro hx
          rw [ZMod.natCast_eq_zero_iff] at hx
          have hle := Nat.le_of_dvd hpos hx
          have hlt := Nat.div_lt_self hm hp.one_lt
          omega
        · rw [nsmul_eq_mul]
          show (p : ZMod m) * ((m / p : ℕ) : ZMod m) = 0
          rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd, ZMod.natCast_self]
      have : {d : ℕ | ∃ x : ZMod m, x ≠ 0 ∧ p • x = 0} = Set.univ :=
        Set.eq_univ_of_forall fun _ => hx_ex
      rw [this]
      exact Set.infinite_univ

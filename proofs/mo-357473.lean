import OMAStatements.S_mo_357473
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_357473.main := by
  have hodd_sqfree_1 : ∀ N : ℕ, N < 7 → OMA.S_mo_357473.OddSqfreeProd 1 N → N = 3 ∨ N = 5 := by
    intro N hN ⟨hodd, hsq, hcard⟩
    have hgt : 1 < N := by
      by_contra h
      interval_cases N <;> simp at hcard
    have hnd : N ≠ 1 := by omega
    interval_cases N
    · exact absurd hodd (by decide)
    · exact Or.inl rfl
    · exact absurd hodd (by decide)
    · exact Or.inr rfl
    · exact absurd hodd (by decide)
  have h7_phi : ∀ n : ℕ, n ≤ 7 → n + Nat.totient n ≠ 7 := by
    have : ∀ n ∈ Finset.range 8, n + Nat.totient n ≠ 7 := by decide
    intro n hn; exact this n (Finset.mem_range.mpr (by omega))
  have h35_phi : ∀ n : ℕ, n ≤ 35 → n + Nat.totient n ≠ 35 := by
    have : ∀ n ∈ Finset.range 36, n + Nat.totient n ≠ 35 := by decide
    intro n hn; exact this n (Finset.mem_range.mpr (by omega))
  have h195_phi : ∀ n : ℕ, n ≤ 195 → n + Nat.totient n ≠ 195 := by
    intro n hn heq
    have hlt : Nat.totient n < n := by
      by_cases h1 : 1 < n
      · exact Nat.totient_lt n h1
      · interval_cases n
        · simp at heq
        · simp at heq
    have hge : 98 ≤ n := by omega
    have hodd : n % 2 = 1 := by
      have heven : Even (Nat.totient n) := Nat.totient_even (by omega)
      rw [even_iff_two_dvd] at heven
      omega
    have hodd_range : n ∈ (Finset.Icc 99 195).filter (fun m => m % 2 = 1) := by
      simp [Finset.mem_filter, Finset.mem_Icc, hodd]; omega
    clear hlt hge hodd hn
    -- Check the 49 odd numbers in [99, 195] fast using prime factorizations!
    have hpp : ∀ p : ℕ, p.Prime → Nat.totient p = p - 1 := fun p hp => Nat.totient_prime hp
    have hp2 : ∀ p : ℕ, p.Prime → Nat.totient (p ^ 2) = p * (p - 1) := fun p hp => by
      rw [Nat.totient_prime_pow hp (by decide : 0 < 2)]; simp
    have hp3 : ∀ p : ℕ, p.Prime → Nat.totient (p ^ 3) = p ^ 2 * (p - 1) := fun p hp => by
      rw [Nat.totient_prime_pow hp (by decide : 0 < 3)]
    have hpq : ∀ p q : ℕ, p.Prime → q.Prime → Nat.Coprime p q →
        Nat.totient (p * q) = (p - 1) * (q - 1) := fun p q hp hq hc => by
      rw [Nat.totient_mul hc, Nat.totient_prime hp, Nat.totient_prime hq]
    have hp2q : ∀ p q : ℕ, p.Prime → q.Prime → Nat.Coprime (p ^ 2) q →
        Nat.totient (p ^ 2 * q) = p * (p - 1) * (q - 1) := fun p q hp hq hc => by
      rw [Nat.totient_mul hc, hp2 p hp, Nat.totient_prime hq]
    have hp3q : ∀ p q : ℕ, p.Prime → q.Prime → Nat.Coprime (p ^ 3) q →
        Nat.totient (p ^ 3 * q) = p ^ 2 * (p - 1) * (q - 1) := fun p q hp hq hc => by
      rw [Nat.totient_mul hc, hp3 p hp, Nat.totient_prime hq]
    have hpqr : ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → Nat.Coprime p (q * r) → Nat.Coprime q r →
        Nat.totient (p * (q * r)) = (p - 1) * ((q - 1) * (r - 1)) := fun p q r hp hq hr hc1 hc2 => by
      rw [Nat.totient_mul hc1, Nat.totient_prime hp, hpq q r hq hr hc2]
    have h49 : ∀ m ∈ ({99, 101, 103, 105, 107, 109, 111, 113, 115, 117, 119, 121, 123, 125,
        127, 129, 131, 133, 135, 137, 139, 141, 143, 145, 147, 149, 151, 153, 155, 157, 159,
        161, 163, 165, 167, 169, 171, 173, 175, 177, 179, 181, 183, 185, 187, 189, 191, 193,
        195} : Finset ℕ), m + Nat.totient m ≠ 195 := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show (99 : ℕ) = 3^2 * 11 by norm_num, hp2q 3 11 (by norm_num) (by norm_num) (by decide)]; norm_num
      · rw [hpp 101 (by norm_num)]; norm_num
      · rw [hpp 103 (by norm_num)]; norm_num
      · rw [show (105 : ℕ) = 3 * (5 * 7) by norm_num, hpqr 3 5 7 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)]; norm_num
      · rw [hpp 107 (by norm_num)]; norm_num
      · rw [hpp 109 (by norm_num)]; norm_num
      · rw [show (111 : ℕ) = 3 * 37 by norm_num, hpq 3 37 (by norm_num) (by norm_num) (by decide)]; norm_num
      · rw [hpp 113 (by norm_num)]; norm_num
      · rw [show (115 : ℕ) = 5 * 23 by norm_num, hpq 5 23 (by norm_num) (by norm_num) (by decide)]; norm_num
      · rw [show (117 : ℕ) = 3^2 * 13 by norm_num, hp2q 3 13 (by norm_num) (by norm_num) (by decide)]; norm_num
      · rw [show (119 : ℕ) = 7 * 17 by norm_num, hpq 7 17 (by norm_num) (by norm_num) (by decide)]; norm_num
      · rw [show (121 : ℕ) = 11^2 by norm_num, hp2 11 (by norm_num)]; norm_num
      · rw [show (123 : ℕ) = 3 * 41 by norm_num, hpq 3 41 (by norm_num) (by norm_num) (by decide)]; norm_num
      · rw [show (125 : ℕ) = 5^3 by norm_num, hp3 5 (by norm_num)]; norm_num
      · rw [hpp 127 (by norm_num)]; norm_num
      · rw [show (129 : ℕ) = 3 * 43 by norm_num, hpq 3 43 (by norm_num) (by norm_num) (by decide)]; norm_num
      · rw [hpp 131 (by norm_num)]; norm_num
      · rw [show (133 : ℕ) = 7 * 19 by norm_num, hpq 7 19 (by norm_num) (by norm_num) (by decide)]; norm_num
      · rw [show (135 : ℕ) = 3^3 * 5 by norm_num, hp3q 3 5 (by norm_num) (by norm_num) (by decide)]; norm_num
      · rw [hpp 137 (by norm_num)]; norm_num
      · rw [hpp 139 (by norm_num)]; norm_num
      · rw [show (141 : ℕ) = 3 * 47 by norm_num, hpq 3 47 (by norm_num) (by norm_num) (by decide)]; norm_num
      · rw [show (143 : ℕ) = 11 * 13 by norm_num, hpq 11 13 (by norm_num) (by norm_num) (by decide)]; norm_num
      · rw [show (145 : ℕ) = 5 * 29 by norm_num, hpq 5 29 (by norm_num) (by norm_num) (by decide)]; norm_num
      · rw [show (147 : ℕ) = 7^2 * 3 by norm_num, hp2q 7 3 (by norm_num) (by norm_num) (by decide)]; norm_num
      · rw [hpp 149 (by norm_num)]; norm_num
      · rw [hpp 151 (by norm_num)]; norm_num
      · rw [show (153 : ℕ) = 3^2 * 17 by norm_num, hp2q 3 17 (by norm_num) (by norm_num) (by decide)]; norm_num
      · rw [show (155 : ℕ) = 5 * 31 by norm_num, hpq 5 31 (by norm_num) (by norm_num) (by decide)]; norm_num
      · rw [hpp 157 (by norm_num)]; norm_num
      · rw [show (159 : ℕ) = 3 * 53 by norm_num, hpq 3 53 (by norm_num) (by norm_num) (by decide)]; norm_num
      · rw [show (161 : ℕ) = 7 * 23 by norm_num, hpq 7 23 (by norm_num) (by norm_num) (by decide)]; norm_num
      · rw [hpp 163 (by norm_num)]; norm_num
      · rw [show (165 : ℕ) = 3 * (5 * 11) by norm_num, hpqr 3 5 11 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)]; norm_num
      · rw [hpp 167 (by norm_num)]; norm_num
      · rw [show (169 : ℕ) = 13^2 by norm_num, hp2 13 (by norm_num)]; norm_num
      · rw [show (171 : ℕ) = 3^2 * 19 by norm_num, hp2q 3 19 (by norm_num) (by norm_num) (by decide)]; norm_num
      · rw [hpp 173 (by norm_num)]; norm_num
      · rw [show (175 : ℕ) = 5^2 * 7 by norm_num, hp2q 5 7 (by norm_num) (by norm_num) (by decide)]; norm_num
      · rw [show (177 : ℕ) = 3 * 59 by norm_num, hpq 3 59 (by norm_num) (by norm_num) (by decide)]; norm_num
      · rw [hpp 179 (by norm_num)]; norm_num
      · rw [hpp 181 (by norm_num)]; norm_num
      · rw [show (183 : ℕ) = 3 * 61 by norm_num, hpq 3 61 (by norm_num) (by norm_num) (by decide)]; norm_num
      · rw [show (185 : ℕ) = 5 * 37 by norm_num, hpq 5 37 (by norm_num) (by norm_num) (by decide)]; norm_num
      · rw [show (187 : ℕ) = 11 * 17 by norm_num, hpq 11 17 (by norm_num) (by norm_num) (by decide)]; norm_num
      · rw [show (189 : ℕ) = 3^3 * 7 by norm_num, hp3q 3 7 (by norm_num) (by norm_num) (by decide)]; norm_num
      · rw [hpp 191 (by norm_num)]; norm_num
      · rw [hpp 193 (by norm_num)]; norm_num
      · rw [show (195 : ℕ) = 3 * (5 * 13) by norm_num, hpqr 3 5 13 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)]; norm_num
    exact h49 n (by
      have hsub : (Finset.Icc 99 195).filter (fun m => m % 2 = 1) =
          ({99, 101, 103, 105, 107, 109, 111, 113, 115, 117, 119, 121, 123, 125,
            127, 129, 131, 133, 135, 137, 139, 141, 143, 145, 147, 149, 151, 153, 155, 157, 159,
            161, 163, 165, 167, 169, 171, 173, 175, 177, 179, 181, 183, 185, 187, 189, 191, 193,
            195} : Finset ℕ) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        omega
      exact hsub ▸ hodd_range) heq
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine ⟨⟨by decide, (by norm_num : Nat.Prime 7).squarefree, ?_⟩, fun n hn => h7_phi n (by omega) hn⟩
    rw [Nat.Prime.primeFactors (by norm_num : Nat.Prime 7)]; simp
  · intro N ⟨h1, h2⟩
    by_contra hlt; push Not at hlt
    rcases hodd_sqfree_1 N hlt h1 with rfl | rfl
    · exact h2 2 (by decide)
    · exact h2 3 (by decide)
  · refine ⟨⟨by decide, ?_, ?_⟩, fun n hn => h35_phi n (by omega) hn⟩
    · have : (35 : ℕ) = 5 * 7 := by norm_num
      rw [this]
      exact (Nat.squarefree_mul (by decide : Nat.Coprime 5 7)).mpr
        ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 7).squarefree⟩
    · have : (35 : ℕ).primeFactors = {5, 7} := by
        rw [show (35 : ℕ) = 5 * 7 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
          Nat.Prime.primeFactors (by norm_num : Nat.Prime 5),
          Nat.Prime.primeFactors (by norm_num : Nat.Prime 7)]
        ext p; simp
      rw [this]; decide
  · intro N ⟨⟨hodd, hsq, hcard⟩, h2⟩
    by_contra hlt; push Not at hlt
    have hcases : N = 15 ∨ N = 21 ∨ N = 33 := by
      obtain ⟨p, q, hpq, hpeq⟩ := Finset.card_eq_two.mp hcard
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hpeq]; simp)
      have hq : q.Prime := Nat.prime_of_mem_primeFactors (by rw [hpeq]; simp)
      have hp_dvd : p ∣ N := Nat.dvd_of_mem_primeFactors (by rw [hpeq]; simp)
      have hq_dvd : q ∣ N := Nat.dvd_of_mem_primeFactors (by rw [hpeq]; simp)
      have hp3 : 3 ≤ p := by
        have := hp.two_le; by_contra h; have h2p : p = 2 := by omega
        exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr (h2p ▸ hp_dvd))
      have hq3 : 3 ≤ q := by
        have := hq.two_le; by_contra h; have h2q : q = 2 := by omega
        exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr (h2q ▸ hq_dvd))
      have heq_prod : N = p * q := by
        have hprod_eq := Nat.prod_primeFactors_of_squarefree hsq
        rw [hpeq, Finset.prod_pair hpq] at hprod_eq
        linarith
      have hsort : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ 3 ≤ a ∧ a < b ∧ N = a * b := by
        rcases lt_or_gt_of_ne hpq with h | h
        · exact ⟨p, q, hp, hq, hp3, h, heq_prod⟩
        · exact ⟨q, p, hq, hp, hq3, h, by linarith⟩
      rcases hsort with ⟨a, b, ha, hb, ha3, hab, rfl⟩
      have ha_le : a ≤ 5 := by nlinarith
      interval_cases a
      · have hb_le : b ≤ 11 := by nlinarith
        interval_cases b <;> first | (exact Or.inl rfl) | (exact Or.inr (Or.inl rfl)) | (exact Or.inr (Or.inr rfl)) | (exfalso; norm_num at hb)
      · norm_num at ha
      · have hb_le : b ≤ 6 := by nlinarith
        interval_cases b <;> (exfalso; norm_num at hb)
    rcases hcases with rfl | rfl | rfl
    · exact h2 9 (by decide)
    · exact h2 11 (by decide)
    · exact h2 17 (by decide)
  · refine ⟨⟨by decide, ?_, ?_⟩, fun n hn => h195_phi n (by omega) hn⟩
    · have : (195 : ℕ) = 3 * (5 * 13) := by norm_num
      rw [this]
      exact (Nat.squarefree_mul (by decide : Nat.Coprime 3 (5 * 13))).mpr
        ⟨(by norm_num : Nat.Prime 3).squarefree,
          (Nat.squarefree_mul (by decide : Nat.Coprime 5 13)).mpr
            ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩
    · rw [show (195 : ℕ) = 3 * (5 * 13) by norm_num,
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num : Nat.Prime 3),
        Nat.Prime.primeFactors (by norm_num : Nat.Prime 5),
        Nat.Prime.primeFactors (by norm_num : Nat.Prime 13)]
      have : ({3} ∪ ({5} ∪ {13}) : Finset ℕ) = {3, 5, 13} := by decide
      rw [this]; decide
  · intro N ⟨⟨hodd, hsq, hcard⟩, h2⟩
    by_contra hlt; push Not at hlt
    have hcases : N = 105 ∨ N = 165 := by
      -- An odd squarefree number with 3 distinct prime factors is p*q*r with 3 <= p < q < r
      obtain ⟨p, q, r, hpq, hpr, hqr, hpeq⟩ := Finset.card_eq_three.mp hcard
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hpeq]; simp)
      have hq : q.Prime := Nat.prime_of_mem_primeFactors (by rw [hpeq]; simp)
      have hr : r.Prime := Nat.prime_of_mem_primeFactors (by rw [hpeq]; simp)
      have hp_dvd : p ∣ N := Nat.dvd_of_mem_primeFactors (by rw [hpeq]; simp)
      have hq_dvd : q ∣ N := Nat.dvd_of_mem_primeFactors (by rw [hpeq]; simp)
      have hr_dvd : r ∣ N := Nat.dvd_of_mem_primeFactors (by rw [hpeq]; simp)
      have hN_ne : N ≠ 0 := hsq.ne_zero
      have hprod_dvd : p * q * r ∣ N := by
        have h1 : Nat.Coprime p q := (hp.coprime_iff_not_dvd.mpr fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
        have h2 : Nat.Coprime p r := (hp.coprime_iff_not_dvd.mpr fun h => hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp h))
        have h3 : Nat.Coprime q r := (hq.coprime_iff_not_dvd.mpr fun h => hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp h))
        have hpq_dvd : p * q ∣ N := h1.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
        exact (h2.mul_left h3).mul_dvd_of_dvd_of_dvd hpq_dvd hr_dvd
      have hle : p * q * r ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero hN_ne) hprod_dvd
      have hp3 : 3 ≤ p := by
        have := hp.two_le; by_contra h; have h2p : p = 2 := by omega
        exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr (h2p ▸ hp_dvd))
      have hq3 : 3 ≤ q := by
        have := hq.two_le; by_contra h; have h2q : q = 2 := by omega
        exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr (h2q ▸ hq_dvd))
      have hr3 : 3 ≤ r := by
        have := hr.two_le; by_contra h; have h2r : r = 2 := by omega
        exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr (h2r ▸ hr_dvd))
      have heq_prod : N = p * q * r := by
        have : N.primeFactors = {p, q, r} := hpeq
        have hprod_eq := Nat.prod_primeFactors_of_squarefree hsq
        rw [this, Finset.prod_insert (by simp [hpq, hpr]), Finset.prod_insert (by simp [hqr]),
          Finset.prod_singleton] at hprod_eq
        linarith
      have hsort : ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ 3 ≤ a ∧ a < b ∧ b < c ∧ N = a * b * c := by
        rcases lt_or_gt_of_ne hpq with hpq' | hqp'
        · rcases lt_or_gt_of_ne hqr with hqr' | hrq'
          · exact ⟨p, q, r, hp, hq, hr, hp3, hpq', hqr', heq_prod⟩
          · rcases lt_or_gt_of_ne hpr with hpr' | hrp'
            · exact ⟨p, r, q, hp, hr, hq, hp3, hpr', hrq', by linarith⟩
            · exact ⟨r, p, q, hr, hp, hq, hr3, hrp', hpq', by linarith⟩
        · rcases lt_or_gt_of_ne hpr with hpr' | hrp'
          · exact ⟨q, p, r, hq, hp, hr, hq3, hqp', hpr', by linarith⟩
          · rcases lt_or_gt_of_ne hqr with hqr' | hrq'
            · exact ⟨q, r, p, hq, hr, hp, hq3, hqr', hrp', by linarith⟩
            · exact ⟨r, q, p, hr, hq, hp, hr3, hrq', hqp', by linarith⟩
      rcases hsort with ⟨a, b, c, ha, hb, hc, ha3, hab, hbc, rfl⟩
      have ha_le : a ≤ 5 := by
        by_contra h
        have ha6 : 6 ≤ a := by omega
        have hb7 : 7 ≤ b := by omega
        have hc8 : 8 ≤ c := by omega
        have h336 : 336 ≤ a * b * c := calc
          336 = 6 * 7 * 8 := by norm_num
          _ ≤ a * b * c := Nat.mul_le_mul (Nat.mul_le_mul ha6 hb7) hc8
        omega
      interval_cases a
      · have hb_le : b ≤ 7 := by nlinarith
        interval_cases b
        · norm_num at hb
        · have hc_le : c ≤ 12 := by nlinarith
          interval_cases c <;> first | (exact Or.inl rfl) | (exact Or.inr rfl) | (exfalso; norm_num at hc)
        · norm_num at hb
        · have hc_le : c ≤ 9 := by nlinarith
          interval_cases c <;> first | (exact Or.inl rfl) | (exact Or.inr rfl) | (exfalso; norm_num at hc)
      · norm_num at ha
      · have hb_le : b ≤ 6 := by nlinarith
        interval_cases b
        · norm_num at hb
    rcases hcases with rfl | rfl
    · exact h2 53 (by decide)
    · exact h2 83 (by decide)

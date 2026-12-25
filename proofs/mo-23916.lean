import OMAStatements.S_mo_23916
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_23916.main := by
  have h4 : 202000 ^ 102007 ≡ 86500 [MOD 4] := by
    have h0 : 202000 ≡ 0 [MOD 4] := by norm_num [Nat.ModEq]
    have h1 := h0.pow 102007
    rw [Nat.zero_pow (Nat.succ_pos 102006)] at h1
    exact h1.trans (by norm_num [Nat.ModEq])
  have h25 : 202000 ^ 102007 ≡ 86500 [MOD 25] := by
    have h0 : 202000 ≡ 0 [MOD 25] := by norm_num [Nat.ModEq]
    have h1 := h0.pow 102007
    rw [Nat.zero_pow (Nat.succ_pos 102006)] at h1
    exact h1.trans (by norm_num [Nat.ModEq])
  have h49 : 202000 ^ 102007 ≡ 86500 [MOD 49] := by
    have hbase : 202000 ≡ 22 [MOD 49] := by norm_num [Nat.ModEq]
    have hphi : 22 ^ 42 ≡ 1 [MOD 49] := by
      have ht : Nat.totient 49 = 42 := by
        rw [show (49 : ℕ) = 7 ^ 2 by norm_num, Nat.totient_prime_pow (by norm_num : Nat.Prime 7) (by norm_num)]
        norm_num
      rw [← ht]
      exact Nat.ModEq.pow_totient (by norm_num : Nat.Coprime 22 49)
    have hrem : 22 ^ 31 ≡ 15 [MOD 49] := by
      have a1 : 22 ^ 2 ≡ 43 [MOD 49] := by norm_num [Nat.ModEq]
      have a2 : 22 ^ 4 ≡ 36 [MOD 49] := by
        calc 22 ^ 4 = (22 ^ 2) ^ 2 := by rw [← pow_mul]
          _ ≡ 43 ^ 2 [MOD 49] := a1.pow 2
          _ ≡ 36 [MOD 49] := by norm_num [Nat.ModEq]
      have a3 : 22 ^ 8 ≡ 22 [MOD 49] := by
        calc 22 ^ 8 = (22 ^ 4) ^ 2 := by rw [← pow_mul]
          _ ≡ 36 ^ 2 [MOD 49] := a2.pow 2
          _ ≡ 22 [MOD 49] := by norm_num [Nat.ModEq]
      have a4 : 22 ^ 16 ≡ 43 [MOD 49] := by
        calc 22 ^ 16 = (22 ^ 8) ^ 2 := by rw [← pow_mul]
          _ ≡ 22 ^ 2 [MOD 49] := a3.pow 2
          _ ≡ 43 [MOD 49] := by norm_num [Nat.ModEq]
      have : 22 ^ 31 = 22 ^ 16 * (22 ^ 8 * (22 ^ 4 * (22 ^ 2 * 22))) := by ring
      rw [this]
      exact (a4.mul (a3.mul (a2.mul (a1.mul Nat.ModEq.rfl)))).trans (by norm_num [Nat.ModEq])
    calc 202000 ^ 102007 ≡ 22 ^ 102007 [MOD 49] := hbase.pow _
      _ = (22 ^ 42) ^ 2428 * 22 ^ 31 := by rw [← pow_mul, ← pow_add]
      _ ≡ 1 ^ 2428 * 15 [MOD 49] := (hphi.pow 2428).mul hrem
      _ ≡ 86500 [MOD 49] := by norm_num [Nat.ModEq]
  have h127 : 202000 ^ 102007 ≡ 86500 [MOD 127] := by
    have hbase : 202000 ≡ 70 [MOD 127] := by norm_num [Nat.ModEq]
    have hphi : 70 ^ 126 ≡ 1 [MOD 127] := by
      have ht : Nat.totient 127 = 126 := Nat.totient_prime (by norm_num)
      rw [← ht]
      exact Nat.ModEq.pow_totient (by norm_num : Nat.Coprime 70 127)
    have hrem : 70 ^ 73 ≡ 13 [MOD 127] := by
      have b0 : 70 ^ (2 ^ 0) ≡ 70 [MOD 127] := by norm_num [Nat.ModEq]
      have b1 : 70 ^ (2 ^ 1) ≡ 74 [MOD 127] := by
        calc 70 ^ (2 ^ 1) = (70 ^ (2 ^ 0)) ^ 2 := by rw [pow_succ, pow_mul]
          _ ≡ 70 ^ 2 [MOD 127] := b0.pow 2
          _ ≡ 74 [MOD 127] := by norm_num [Nat.ModEq]
      have b2 : 70 ^ (2 ^ 2) ≡ 15 [MOD 127] := by
        calc 70 ^ (2 ^ 2) = (70 ^ (2 ^ 1)) ^ 2 := by rw [pow_succ, pow_mul]
          _ ≡ 74 ^ 2 [MOD 127] := b1.pow 2
          _ ≡ 15 [MOD 127] := by norm_num [Nat.ModEq]
      have b3 : 70 ^ (2 ^ 3) ≡ 98 [MOD 127] := by
        calc 70 ^ (2 ^ 3) = (70 ^ (2 ^ 2)) ^ 2 := by rw [pow_succ, pow_mul]
          _ ≡ 15 ^ 2 [MOD 127] := b2.pow 2
          _ ≡ 98 [MOD 127] := by norm_num [Nat.ModEq]
      have b4 : 70 ^ (2 ^ 4) ≡ 79 [MOD 127] := by
        calc 70 ^ (2 ^ 4) = (70 ^ (2 ^ 3)) ^ 2 := by rw [pow_succ, pow_mul]
          _ ≡ 98 ^ 2 [MOD 127] := b3.pow 2
          _ ≡ 79 [MOD 127] := by norm_num [Nat.ModEq]
      have b5 : 70 ^ (2 ^ 5) ≡ 18 [MOD 127] := by
        calc 70 ^ (2 ^ 5) = (70 ^ (2 ^ 4)) ^ 2 := by rw [pow_succ, pow_mul]
          _ ≡ 79 ^ 2 [MOD 127] := b4.pow 2
          _ ≡ 18 [MOD 127] := by norm_num [Nat.ModEq]
      have b6 : 70 ^ (2 ^ 6) ≡ 70 [MOD 127] := by
        calc 70 ^ (2 ^ 6) = (70 ^ (2 ^ 5)) ^ 2 := by rw [pow_succ, pow_mul]
          _ ≡ 18 ^ 2 [MOD 127] := b5.pow 2
          _ ≡ 70 [MOD 127] := by norm_num [Nat.ModEq]
      have : 70 ^ 73 = 70 ^ (2 ^ 6) * (70 ^ (2 ^ 3) * 70 ^ (2 ^ 0)) := by
        rw [← pow_add, ← pow_add]
        norm_num
      rw [this]
      exact (b6.mul (b3.mul b0)).trans (by norm_num [Nat.ModEq])
    calc 202000 ^ 102007 ≡ 70 ^ 102007 [MOD 127] := hbase.pow _
      _ = (70 ^ 126) ^ 809 * 70 ^ 73 := by rw [← pow_mul, ← pow_add]
      _ ≡ 1 ^ 809 * 13 [MOD 127] := (hphi.pow 809).mul hrem
      _ ≡ 86500 [MOD 127] := by norm_num [Nat.ModEq]
  have h100 : 202000 ^ 102007 ≡ 86500 [MOD 100] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime 4 25)).mp ⟨h4, h25⟩
  have h4900 : 202000 ^ 102007 ≡ 86500 [MOD 4900] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime 100 49)).mp ⟨h100, h49⟩
  have hexp : 202000 ^ 102007 ≡ 86500 [MOD 622300] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime 4900 127)).mp ⟨h4900, h127⟩
  have hpow_eq : ∀ E : ℕ, E ≡ 86500 [MOD 622300] → 113317 ^ E ≡ 113317 ^ 86500 [MOD 622301] := by
    intro E hE
    have hmod := Nat.div_add_mod E 622300
    have hrem : E % 622300 = 86500 := Eq.trans hE (Nat.mod_eq_of_lt (by decide : 86500 < 622300))
    have hf : 113317 ^ 622300 ≡ 1 [MOD 622301] := by
      have ht : Nat.totient 622301 = 622300 := Nat.totient_prime (by norm_num)
      rw [← ht]
      exact Nat.ModEq.pow_totient (by norm_num : Nat.Coprime 113317 622301)
    calc 113317 ^ E
        = 113317 ^ (622300 * (E / 622300) + 86500) := by rw [← hrem, hmod]
      _ = (113317 ^ 622300) ^ (E / 622300) * 113317 ^ 86500 := by rw [pow_add, pow_mul]
      _ ≡ 1 ^ (E / 622300) * 113317 ^ 86500 [MOD 622301] := (hf.pow _).mul Nat.ModEq.rfl
      _ = 113317 ^ 86500 := by rw [one_pow, one_mul]
  have hval : 113317 ^ 86500 ≡ 151627 [MOD 622301] := by
    have s0 : 113317 ^ (2 ^ 0) ≡ 113317 [MOD 622301] := by norm_num [Nat.ModEq]
    have s1 : 113317 ^ (2 ^ 1) ≡ 183655 [MOD 622301] := by
      calc 113317 ^ (2 ^ 1) = (113317 ^ (2 ^ 0)) ^ 2 := by rw [pow_succ, pow_mul]
        _ ≡ 113317 ^ 2 [MOD 622301] := s0.pow 2
        _ ≡ 183655 [MOD 622301] := by norm_num [Nat.ModEq]
    have s2 : 113317 ^ (2 ^ 2) ≡ 444825 [MOD 622301] := by
      calc 113317 ^ (2 ^ 2) = (113317 ^ (2 ^ 1)) ^ 2 := by rw [pow_succ, pow_mul]
        _ ≡ 183655 ^ 2 [MOD 622301] := s1.pow 2
        _ ≡ 444825 [MOD 622301] := by norm_num [Nat.ModEq]
    have s3 : 113317 ^ (2 ^ 3) ≡ 587762 [MOD 622301] := by
      calc 113317 ^ (2 ^ 3) = (113317 ^ (2 ^ 2)) ^ 2 := by rw [pow_succ, pow_mul]
        _ ≡ 444825 ^ 2 [MOD 622301] := s2.pow 2
        _ ≡ 587762 [MOD 622301] := by norm_num [Nat.ModEq]
    have s4 : 113317 ^ (2 ^ 4) ≡ 613805 [MOD 622301] := by
      calc 113317 ^ (2 ^ 4) = (113317 ^ (2 ^ 3)) ^ 2 := by rw [pow_succ, pow_mul]
        _ ≡ 587762 ^ 2 [MOD 622301] := s3.pow 2
        _ ≡ 613805 [MOD 622301] := by norm_num [Nat.ModEq]
    have s5 : 113317 ^ (2 ^ 5) ≡ 617401 [MOD 622301] := by
      calc 113317 ^ (2 ^ 5) = (113317 ^ (2 ^ 4)) ^ 2 := by rw [pow_succ, pow_mul]
        _ ≡ 613805 ^ 2 [MOD 622301] := s4.pow 2
        _ ≡ 617401 [MOD 622301] := by norm_num [Nat.ModEq]
    have s6 : 113317 ^ (2 ^ 6) ≡ 362562 [MOD 622301] := by
      calc 113317 ^ (2 ^ 6) = (113317 ^ (2 ^ 5)) ^ 2 := by rw [pow_succ, pow_mul]
        _ ≡ 617401 ^ 2 [MOD 622301] := s5.pow 2
        _ ≡ 362562 [MOD 622301] := by norm_num [Nat.ModEq]
    have s7 : 113317 ^ (2 ^ 7) ≡ 74410 [MOD 622301] := by
      calc 113317 ^ (2 ^ 7) = (113317 ^ (2 ^ 6)) ^ 2 := by rw [pow_succ, pow_mul]
        _ ≡ 362562 ^ 2 [MOD 622301] := s6.pow 2
        _ ≡ 74410 [MOD 622301] := by norm_num [Nat.ModEq]
    have s8 : 113317 ^ (2 ^ 8) ≡ 236103 [MOD 622301] := by
      calc 113317 ^ (2 ^ 8) = (113317 ^ (2 ^ 7)) ^ 2 := by rw [pow_succ, pow_mul]
        _ ≡ 74410 ^ 2 [MOD 622301] := s7.pow 2
        _ ≡ 236103 [MOD 622301] := by norm_num [Nat.ModEq]
    have s9 : 113317 ^ (2 ^ 9) ≡ 147631 [MOD 622301] := by
      calc 113317 ^ (2 ^ 9) = (113317 ^ (2 ^ 8)) ^ 2 := by rw [pow_succ, pow_mul]
        _ ≡ 236103 ^ 2 [MOD 622301] := s8.pow 2
        _ ≡ 147631 [MOD 622301] := by norm_num [Nat.ModEq]
    have s10 : 113317 ^ (2 ^ 10) ≡ 64238 [MOD 622301] := by
      calc 113317 ^ (2 ^ 10) = (113317 ^ (2 ^ 9)) ^ 2 := by rw [pow_succ, pow_mul]
        _ ≡ 147631 ^ 2 [MOD 622301] := s9.pow 2
        _ ≡ 64238 [MOD 622301] := by norm_num [Nat.ModEq]
    have s11 : 113317 ^ (2 ^ 11) ≡ 42713 [MOD 622301] := by
      calc 113317 ^ (2 ^ 11) = (113317 ^ (2 ^ 10)) ^ 2 := by rw [pow_succ, pow_mul]
        _ ≡ 64238 ^ 2 [MOD 622301] := s10.pow 2
        _ ≡ 42713 [MOD 622301] := by norm_num [Nat.ModEq]
    have s12 : 113317 ^ (2 ^ 12) ≡ 436138 [MOD 622301] := by
      calc 113317 ^ (2 ^ 12) = (113317 ^ (2 ^ 11)) ^ 2 := by rw [pow_succ, pow_mul]
        _ ≡ 42713 ^ 2 [MOD 622301] := s11.pow 2
        _ ≡ 436138 [MOD 622301] := by norm_num [Nat.ModEq]
    have s13 : 113317 ^ (2 ^ 13) ≡ 97578 [MOD 622301] := by
      calc 113317 ^ (2 ^ 13) = (113317 ^ (2 ^ 12)) ^ 2 := by rw [pow_succ, pow_mul]
        _ ≡ 436138 ^ 2 [MOD 622301] := s12.pow 2
        _ ≡ 97578 [MOD 622301] := by norm_num [Nat.ModEq]
    have s14 : 113317 ^ (2 ^ 14) ≡ 260784 [MOD 622301] := by
      calc 113317 ^ (2 ^ 14) = (113317 ^ (2 ^ 13)) ^ 2 := by rw [pow_succ, pow_mul]
        _ ≡ 97578 ^ 2 [MOD 622301] := s13.pow 2
        _ ≡ 260784 [MOD 622301] := by norm_num [Nat.ModEq]
    have s15 : 113317 ^ (2 ^ 15) ≡ 129871 [MOD 622301] := by
      calc 113317 ^ (2 ^ 15) = (113317 ^ (2 ^ 14)) ^ 2 := by rw [pow_succ, pow_mul]
        _ ≡ 260784 ^ 2 [MOD 622301] := s14.pow 2
        _ ≡ 129871 [MOD 622301] := by norm_num [Nat.ModEq]
    have s16 : 113317 ^ (2 ^ 16) ≡ 252638 [MOD 622301] := by
      calc 113317 ^ (2 ^ 16) = (113317 ^ (2 ^ 15)) ^ 2 := by rw [pow_succ, pow_mul]
        _ ≡ 129871 ^ 2 [MOD 622301] := s15.pow 2
        _ ≡ 252638 [MOD 622301] := by norm_num [Nat.ModEq]
    have hexp_eq : 113317 ^ 86500 = 113317 ^ (2 ^ 2) * (113317 ^ (2 ^ 5) * (113317 ^ (2 ^ 6) * (113317 ^ (2 ^ 7) * (113317 ^ (2 ^ 8) * (113317 ^ (2 ^ 12) * (113317 ^ (2 ^ 14) * 113317 ^ (2 ^ 16))))))) := by
      repeat rw [← pow_add]
      norm_num
    rw [hexp_eq]
    have r0 : 113317 ^ (2 ^ 16) ≡ 252638 [MOD 622301] := s16
    have r1 : 113317 ^ (2 ^ 14) * (113317 ^ (2 ^ 16)) ≡ 319021 [MOD 622301] :=
      (s14.mul r0).trans (by norm_num [Nat.ModEq])
    have r2 : 113317 ^ (2 ^ 12) * (113317 ^ (2 ^ 14) * (113317 ^ (2 ^ 16))) ≡ 11813 [MOD 622301] :=
      (s12.mul r1).trans (by norm_num [Nat.ModEq])
    have r3 : 113317 ^ (2 ^ 8) * (113317 ^ (2 ^ 12) * (113317 ^ (2 ^ 14) * (113317 ^ (2 ^ 16)))) ≡ 553958 [MOD 622301] :=
      (s8.mul r2).trans (by norm_num [Nat.ModEq])
    have r4 : 113317 ^ (2 ^ 7) * (113317 ^ (2 ^ 8) * (113317 ^ (2 ^ 12) * (113317 ^ (2 ^ 14) * (113317 ^ (2 ^ 16))))) ≡ 41142 [MOD 622301] :=
      (s7.mul r3).trans (by norm_num [Nat.ModEq])
    have r5 : 113317 ^ (2 ^ 6) * (113317 ^ (2 ^ 7) * (113317 ^ (2 ^ 8) * (113317 ^ (2 ^ 12) * (113317 ^ (2 ^ 14) * (113317 ^ (2 ^ 16)))))) ≡ 593135 [MOD 622301] :=
      (s6.mul r4).trans (by norm_num [Nat.ModEq])
    have r6 : 113317 ^ (2 ^ 5) * (113317 ^ (2 ^ 6) * (113317 ^ (2 ^ 7) * (113317 ^ (2 ^ 8) * (113317 ^ (2 ^ 12) * (113317 ^ (2 ^ 14) * (113317 ^ (2 ^ 16))))))) ≡ 406471 [MOD 622301] :=
      (s5.mul r5).trans (by norm_num [Nat.ModEq])
    have r7 : 113317 ^ (2 ^ 2) * (113317 ^ (2 ^ 5) * (113317 ^ (2 ^ 6) * (113317 ^ (2 ^ 7) * (113317 ^ (2 ^ 8) * (113317 ^ (2 ^ 12) * (113317 ^ (2 ^ 14) * (113317 ^ (2 ^ 16)))))))) ≡ 151627 [MOD 622301] :=
      (s2.mul r6).trans (by norm_num [Nat.ModEq])
    exact r7
  have hfin : 113317 ^ (202000 ^ 102007) % 622301 = 151627 % 622301 := (hpow_eq (202000 ^ 102007) hexp).trans hval
  exact hfin.trans (Nat.mod_eq_of_lt (by decide))

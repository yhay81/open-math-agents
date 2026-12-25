import OMAStatements.S_mo_383089
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_383089.main := by
  refine ⟨?_, fun P B₁ B₂ S hdisj h1 h2 ↦ Set.eq_empty_of_subset_empty (hdisj ▸ Set.subset_inter h1 h2)⟩
  intro q hq hq2
  have hpr : q.Prime := hq.out
  have hcard : Fintype.card (ZMod q)ˣ = q - 1 := ZMod.card_units q
  have hneg_ne : (-1 : (ZMod q)ˣ) ≠ 1 := by
    intro h
    have hv := congrArg Units.val h
    change (-1 : ZMod q) = 1 at hv
    have h2 : (2 : ZMod q) = 0 := by linear_combination -hv
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2
    have := Nat.le_of_dvd (by omega) hd
    have := hpr.two_le
    omega
  have hneg_ord : orderOf (-1 : (ZMod q)ˣ) = 2 := by
    refine orderOf_eq_prime ?_ hneg_ne
    exact Units.ext (by simp [sq])
  have hneg_uniq : ∀ y : (ZMod q)ˣ, y ^ 2 = 1 → y ≠ 1 → y = -1 := by
    intro y hy hne
    have hv : ((y : ZMod q) - 1) * ((y : ZMod q) + 1) = 0 := by
      have hval := congrArg Units.val hy
      change (y : ZMod q) ^ 2 = 1 at hval
      linear_combination hval
    rcases mul_eq_zero.mp hv with h1 | h2
    · exact (hne (Units.ext (sub_eq_zero.mp h1))).elim
    · exact Units.ext (by change (y : ZMod q) = -1; linear_combination h2)
  have heven_iff : ∀ x : (ZMod q)ˣ, (∃ ν : ℕ, 1 ≤ ν ∧ x ^ ν = -1) ↔ Even (orderOf x) := by
    intro x
    constructor
    · rintro ⟨ν, hν, hxn⟩
      have h2ν : x ^ (2 * ν) = 1 := by
        rw [mul_comm, pow_mul, hxn]; exact Units.ext (by simp [sq])
      have hdvd : orderOf x ∣ 2 * ν := orderOf_dvd_of_pow_eq_one h2ν
      have hndvd : ¬ orderOf x ∣ ν := fun hd ↦ hneg_ne (by
        rw [← hxn]; exact orderOf_dvd_iff_pow_eq_one.mp hd)
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      have hcop : Nat.Coprime (orderOf x) 2 := hodd.coprime_two_right
      exact hndvd (hcop.dvd_of_dvd_mul_left hdvd)
    · rintro ⟨k, hk⟩
      have hd_pos : 0 < orderOf x := orderOf_pos x
      have hk_pos : 1 ≤ k := by omega
      refine ⟨k, hk_pos, hneg_uniq (x ^ k) ?_ ?_⟩
      · rw [← pow_mul, show k * 2 = orderOf x by omega]; exact pow_orderOf_eq_one x
      · intro h1
        have hle := orderOf_le_of_pow_eq_one hk_pos h1
        omega
  refine ⟨heven_iff, ?_⟩
  dsimp only
  let a : ℕ := padicValNat 2 (q - 1)
  let m : ℕ := (q - 1) / 2 ^ a
  have hqm_pos : 0 < q - 1 := by have := hpr.two_le; omega
  have hpow_dvd : 2 ^ a ∣ q - 1 := pow_padicValNat_dvd
  have hm_mul : 2 ^ a * m = q - 1 := Nat.mul_div_cancel' hpow_dvd
  have hm_odd : Odd m := by
    by_contra hne
    rw [Nat.not_odd_iff_even] at hne
    obtain ⟨t, ht⟩ := hne
    have hsucc_dvd : 2 ^ (a + 1) ∣ q - 1 := ⟨t, by rw [← hm_mul, ht, pow_succ]; ring⟩
    have hle := (padicValNat_dvd_iff_le hqm_pos.ne').mp hsucc_dvd
    omega
  have hm_pos : 0 < m := by
    by_contra hm0
    have h0 : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [h0, mul_zero] at hm_mul; omega
  have hodd_iff : ∀ x : (ZMod q)ˣ, ¬ Even (orderOf x) ↔ x ^ m = 1 := by
    intro x
    have hd_dvd : orderOf x ∣ 2 ^ a * m := by
      rw [hm_mul, ← hcard]; exact orderOf_dvd_card
    constructor
    · intro hne
      rw [Nat.not_even_iff_odd] at hne
      have hcop : Nat.Coprime (orderOf x) (2 ^ a) := (hne.coprime_two_right).pow_right a
      exact orderOf_dvd_iff_pow_eq_one.mp (hcop.dvd_of_dvd_mul_left hd_dvd)
    · intro hxm hev
      have hd_m : orderOf x ∣ m := orderOf_dvd_of_pow_eq_one hxm
      have h2_d : 2 ∣ orderOf x := hev.two_dvd
      have h2_m : 2 ∣ m := dvd_trans h2_d hd_m
      have := hm_odd
      obtain ⟨t, ht⟩ := this
      obtain ⟨s, hs⟩ := h2_m
      omega
  obtain ⟨g, hg⟩ := (IsCyclic.exists_generator (α := (ZMod q)ˣ))
  have hg_ord : orderOf g = q - 1 := by
    rw [← hcard, ← Nat.card_eq_fintype_card]; exact orderOf_eq_card_of_forall_mem_zpowers hg
  have hodd_card : (Finset.univ.filter (fun x : (ZMod q)ˣ ↦ ¬ Even (orderOf x))).card = m := by
    let emb : Fin m ↪ (ZMod q)ˣ :=
      ⟨fun i ↦ g ^ (2 ^ a * i.val), fun i j hij ↦ by
        have hlt_i : i.val < m := i.2
        have hlt_j : j.val < m := j.2
        have hpow_eq : g ^ (2 ^ a * i.val) = g ^ (2 ^ a * j.val) := hij
        have hmod : 2 ^ a * i.val ≡ 2 ^ a * j.val [MOD q - 1] := by
          rw [← hg_ord]; exact pow_eq_pow_iff_modEq.mp hpow_eq
        have hle_i : 2 ^ a * i.val < q - 1 := by
          calc 2 ^ a * i.val < 2 ^ a * m := Nat.mul_lt_mul_of_pos_left hlt_i (by positivity)
            _ = q - 1 := hm_mul
        have hle_j : 2 ^ a * j.val < q - 1 := by
          calc 2 ^ a * j.val < 2 ^ a * m := Nat.mul_lt_mul_of_pos_left hlt_j (by positivity)
            _ = q - 1 := hm_mul
        have heq_mul : 2 ^ a * i.val = 2 ^ a * j.val := by
          change (2 ^ a * i.val) % (q - 1) = (2 ^ a * j.val) % (q - 1) at hmod
          rwa [Nat.mod_eq_of_lt hle_i, Nat.mod_eq_of_lt hle_j] at hmod
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by positivity) heq_mul)⟩
    have hset : Finset.univ.filter (fun x : (ZMod q)ˣ ↦ ¬ Even (orderOf x)) = Finset.univ.map emb := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hodd_iff]
      constructor
      · intro hxm
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
        let N : ℤ := ((q - 1 : ℕ) : ℤ)
        have hN_pos : 0 < N := by change (0 : ℤ) < ((q - 1 : ℕ) : ℤ); exact_mod_cast hqm_pos
        have h1 : 0 ≤ k % N := Int.emod_nonneg k hN_pos.ne'
        have h2 : k % N < N := Int.emod_lt_of_pos k hN_pos
        let r := (k % N).toNat
        have hr_eq : (r : ℤ) = k % N := Int.toNat_of_nonneg h1
        have hr_lt : r < q - 1 := by
          have : (r : ℤ) < ((q - 1 : ℕ) : ℤ) := by rw [hr_eq]; exact h2
          exact_mod_cast this
        have hgr : g ^ r = x := by
          rw [← hk, ← zpow_natCast, hr_eq]
          change g ^ (k % ((q - 1 : ℕ) : ℤ)) = g ^ k
          rw [← hg_ord, zpow_mod_orderOf]
        have hdvd_rm : q - 1 ∣ r * m := by
          rw [← hg_ord]; exact orderOf_dvd_of_pow_eq_one (by rw [pow_mul, hgr, hxm])
        rw [← hm_mul] at hdvd_rm
        have h2a_r : 2 ^ a ∣ r := by
          exact (mul_dvd_mul_iff_right hm_pos.ne').mp hdvd_rm
        obtain ⟨t, ht⟩ := h2a_r
        have ht_lt : t < m := by
          have : 2 ^ a * t < 2 ^ a * m := by rw [← ht, hm_mul]; exact hr_lt
          exact Nat.lt_of_mul_lt_mul_left this
        exact ⟨⟨t, ht_lt⟩, by change g ^ (2 ^ a * t) = x; rw [← ht, hgr]⟩
      · rintro ⟨i, rfl⟩
        change (g ^ (2 ^ a * i.val)) ^ m = 1
        rw [← pow_mul, show 2 ^ a * i.val * m = (q - 1) * i.val by rw [← hm_mul]; ring,
          pow_mul, ← hg_ord, pow_orderOf_eq_one, one_pow]
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hsum : (Finset.univ.filter (fun x : (ZMod q)ˣ ↦ Even (orderOf x))).card +
      (Finset.univ.filter (fun x : (ZMod q)ˣ ↦ ¬ Even (orderOf x))).card = q - 1 := by
    have hun : Finset.univ.filter (fun x : (ZMod q)ˣ ↦ Even (orderOf x)) ∪ Finset.univ.filter (fun x : (ZMod q)ˣ ↦ ¬ Even (orderOf x)) = Finset.univ := by
      ext x; simp [Nat.even_or_odd]
    have hdj : Disjoint (Finset.univ.filter (fun x : (ZMod q)ˣ ↦ Even (orderOf x))) (Finset.univ.filter (fun x : (ZMod q)ˣ ↦ ¬ Even (orderOf x))) := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; exact h2 h1
    rw [← Finset.card_union_of_disjoint hdj, hun, Finset.card_univ, hcard]
  rw [hodd_card] at hsum
  have hev_card : ((Finset.univ.filter (fun x : (ZMod q)ˣ ↦ Even (orderOf x))).card : ℚ) =
      ((q - 1 : ℕ) : ℚ) - (m : ℚ) := by
    have : (Finset.univ.filter (fun x : (ZMod q)ˣ ↦ Even (orderOf x))).card = (q - 1) - m := by omega
    rw [this, Nat.cast_sub (by rw [← hm_mul]; exact Nat.le_mul_of_pos_left m (by positivity))]
  have hqm_cast : ((q - 1 : ℕ) : ℚ) = (2 : ℚ) ^ a * (m : ℚ) := by exact_mod_cast hm_mul.symm
  have hq_ne : ((q - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hqm_pos.ne'
  have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast hm_pos.ne'
  have h2a_ne : (2 : ℚ) ^ a ≠ 0 := by positivity
  rw [hev_card, hqm_cast, one_div, inv_pow]
  field_simp [hm_ne, h2a_ne]
  dsimp only [a]
  ring

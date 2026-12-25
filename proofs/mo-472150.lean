import OMAStatements.S_mo_472150
import Mathlib

namespace OMA.S_mo_472150_P

open OMA.S_mo_472150

private lemma jordan_one (k : ℕ) : jordan k 1 = 1 := by
  simp [jordan]

private lemma jordan_mul_coprime (k m n : ℕ) (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) :
    jordan k (m * n) = jordan k m * jordan k n := by
  unfold jordan
  have hpf : (m * n).primeFactors = m.primeFactors ∪ n.primeFactors :=
    Nat.primeFactors_mul hm.ne' hn.ne'
  have hdisj : Disjoint m.primeFactors n.primeFactors := h.disjoint_primeFactors
  rw [hpf, Finset.prod_union hdisj, Nat.cast_mul, mul_pow]
  ring

private lemma jordan_prime_pow (k p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) :
    jordan k (p ^ e) = ((p : ℚ) ^ k) ^ e - ((p : ℚ) ^ k) ^ (e - 1) := by
  unfold jordan
  have hpf : (p ^ e).primeFactors = {p} := by
    rw [Nat.primeFactors_pow p (by omega : e ≠ 0), hp.primeFactors]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpk0 : (p : ℚ) ^ k ≠ 0 := pow_ne_zero k hp0
  rw [hpf, Finset.prod_singleton, Nat.cast_pow]
  have hpow : ((p : ℚ) ^ e) ^ k = ((p : ℚ) ^ k) ^ e := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hpow, mul_sub, mul_one, mul_one_div]
  congr 1
  have heq : e = (e - 1) + 1 := (Nat.sub_add_cancel he).symm
  conv_lhs => rw [heq, pow_succ]
  exact mul_div_cancel_right₀ _ hpk0

private lemma sum_divisors_prime_pow (k p e : ℕ) (hp : p.Prime) :
    ∑ d ∈ (p ^ e).divisors, jordan k d = ((p ^ e : ℕ) : ℚ) ^ k := by
  induction e with
  | zero =>
    simp [jordan_one]
  | succ e ih =>
    have hdiv : (p ^ (e + 1)).divisors = insert (p ^ (e + 1)) (p ^ e).divisors := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_insert, ne_eq, pow_eq_zero_iff', hp.ne_zero,
        false_and, not_false_eq_true, and_true]
      rw [Nat.dvd_prime_pow hp, Nat.dvd_prime_pow hp]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rcases eq_or_lt_of_le hi with rfl | hlt
        · left; rfl
        · right; exact ⟨i, Nat.lt_succ_iff.mp hlt, rfl⟩
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨e + 1, le_rfl, rfl⟩
        · exact ⟨i, Nat.le_succ_of_le hi, rfl⟩
    have hnotmem : p ^ (e + 1) ∉ (p ^ e).divisors := by
      intro h
      have hdvd : p ^ (e + 1) ∣ p ^ e := (Nat.mem_divisors.mp h).1
      have hle : p ^ (e + 1) ≤ p ^ e := Nat.le_of_dvd (pow_pos hp.pos e) hdvd
      have hlt : p ^ e < p ^ (e + 1) := by
        rw [pow_succ]
        exact lt_mul_of_one_lt_right (pow_pos hp.pos e) hp.one_lt
      omega
    rw [hdiv, Finset.sum_insert hnotmem, ih, jordan_prime_pow k p (e + 1) hp (Nat.succ_pos e)]
    simp only [Nat.add_sub_cancel, Nat.cast_pow]
    have h1 : ((p : ℚ) ^ e) ^ k = ((p : ℚ) ^ k) ^ e := by rw [← pow_mul, ← pow_mul, mul_comm]
    have h2 : ((p : ℚ) ^ (e + 1)) ^ k = ((p : ℚ) ^ k) ^ (e + 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [h1, h2]
    ring

private lemma sum_divisors_mul_coprime (k m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) :
    ∑ d ∈ (m * n).divisors, jordan k d =
      (∑ d ∈ m.divisors, jordan k d) * (∑ d ∈ n.divisors, jordan k d) := by
  rw [Finset.sum_mul_sum]
  have hbij : (m.divisors ×ˢ n.divisors).image (fun ab => ab.1 * ab.2) = (m * n).divisors := by
    ext d
    simp only [Finset.mem_image, Finset.mem_product, Nat.mem_divisors, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨⟨ha, _⟩, ⟨hb, _⟩⟩, rfl⟩
      exact ⟨mul_dvd_mul ha hb, mul_ne_zero hm.ne' hn.ne'⟩
    · rintro ⟨hd, _⟩
      refine ⟨Nat.gcd d m, Nat.gcd d n,
        ⟨⟨Nat.gcd_dvd_right d m, hm.ne'⟩, ⟨Nat.gcd_dvd_right d n, hn.ne'⟩⟩, ?_⟩
      have hcg : Nat.Coprime (Nat.gcd d m) (Nat.gcd d n) :=
        (hcop.coprime_dvd_left (Nat.gcd_dvd_right d m)).coprime_dvd_right (Nat.gcd_dvd_right d n)
      apply Nat.dvd_antisymm
      · exact hcg.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d m) (Nat.gcd_dvd_left d n)
      · rcases hd with ⟨q, hq⟩
        by_contra hnot
        have hpos_d : 0 < d := Nat.pos_of_dvd_of_pos ⟨q, hq⟩ (Nat.mul_pos hm hn)
        have hd_dvd : d ∣ Nat.gcd d m * Nat.gcd d n := by
          rw [← Nat.factorization_le_iff_dvd hpos_d.ne' (Nat.mul_pos (Nat.gcd_pos_of_pos_right d hm) (Nat.gcd_pos_of_pos_right d hn)).ne']
          intro p
          rw [Nat.factorization_mul (Nat.gcd_pos_of_pos_right d hm).ne' (Nat.gcd_pos_of_pos_right d hn).ne']
          simp only [Finsupp.add_apply]
          by_cases hp : p.Prime
          · rw [Nat.factorization_gcd hpos_d.ne' hm.ne', Nat.factorization_gcd hpos_d.ne' hn.ne']
            simp only [Finsupp.inf_apply]
            have hmn : m.factorization p = 0 ∨ n.factorization p = 0 := by
              by_contra hboth
              push Not at hboth
              have hpm : p ∣ m := Nat.dvd_of_factorization_pos hboth.1
              have hpn : p ∣ n := Nat.dvd_of_factorization_pos hboth.2
              have : p ∣ Nat.gcd m n := Nat.dvd_gcd hpm hpn
              rw [hcop] at this
              exact hp.not_dvd_one this
            have hdle : d.factorization p ≤ m.factorization p + n.factorization p := by
              have := (Nat.factorization_le_iff_dvd hpos_d.ne' (Nat.mul_pos hm hn).ne').mpr ⟨q, hq⟩ p
              rwa [Nat.factorization_mul hm.ne' hn.ne', Finsupp.add_apply] at this
            rcases hmn with hm0 | hn0 <;> omega
          · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
        exact hnot hd_dvd
  have hinj : Set.InjOn (fun ab : ℕ × ℕ => ab.1 * ab.2) (m.divisors ×ˢ n.divisors : Finset (ℕ × ℕ)) := by
    intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at h1 h2
    have ha12 : Nat.Coprime a1 b2 := (hcop.coprime_dvd_left h1.1.1).coprime_dvd_right h2.2.1
    have ha21 : Nat.Coprime a2 b1 := (hcop.coprime_dvd_left h2.1.1).coprime_dvd_right h1.2.1
    have h12 : a1 ∣ a2 := ha12.dvd_of_dvd_mul_right (by rw [← heq]; exact dvd_mul_right a1 b1)
    have h21 : a2 ∣ a1 := ha21.dvd_of_dvd_mul_right (by rw [heq]; exact dvd_mul_right a2 b2)
    have ha : a1 = a2 := Nat.dvd_antisymm h12 h21
    have hb : b1 = b2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos h1.1.1 hm) (ha ▸ heq)
    exact Prod.ext ha hb
  rw [← hbij, Finset.sum_image hinj, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun ab hab => ?_
  simp only [Finset.mem_product, Nat.mem_divisors] at hab
  exact jordan_mul_coprime k ab.1 ab.2
    (Nat.pos_of_dvd_of_pos hab.1.1 hm) (Nat.pos_of_dvd_of_pos hab.2.1 hn)
    ((hcop.coprime_dvd_left hab.1.1).coprime_dvd_right hab.2.1)

end OMA.S_mo_472150_P

theorem OMA.solution : type_of% @OMA.S_mo_472150.main := by
  intro k n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1
      simp [OMA.S_mo_472150_P.jordan_one]
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      set e := n.factorization p
      have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp hn.ne' (Nat.minFac_dvd n)
      have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      set m := n / p ^ e
      have hmul : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
      have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
      have hm_pos : 0 < m := Nat.pos_of_mul_pos_left (hmul.symm ▸ hn)
      have hcop : Nat.Coprime (p ^ e) m := by
        apply Nat.Coprime.pow_left
        rw [hp.coprime_iff_not_dvd]
        intro hpm
        have hpe1 : p ^ (e + 1) ∣ n := by
          rw [← hmul, pow_succ]
          exact mul_dvd_mul_left (p ^ e) hpm
        have hle : e + 1 ≤ e :=
          (hp.pow_dvd_iff_le_factorization hn.ne').mp hpe1
        omega
      have hm_lt : m < n := by
        have : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega : e ≠ 0)
        nlinarith
      rw [← hmul, OMA.S_mo_472150_P.sum_divisors_mul_coprime k (p ^ e) m hpe_pos hm_pos hcop,
          OMA.S_mo_472150_P.sum_divisors_prime_pow k p e hp, ih m hm_lt hm_pos,
          Nat.cast_mul, mul_pow]

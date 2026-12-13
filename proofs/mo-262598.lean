import OMAStatements.S_mo_262598
import Mathlib.GroupTheory.Sylow

namespace MO262598Proof

private lemma card_sylow_eq_prime {G : Type} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hcard : Nat.card G = p * q) (P : Sylow p G) :
    Nat.card P = p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Sylow.card_eq_multiplicity P, hcard]
  have hfac : (p * q).factorization p = 1 := by
    rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
      hp.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)),
      add_zero]
  rw [hfac, pow_one]

private lemma sylow_dvd_other_prime {G : Type} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hcard : Nat.card G = p * q) :
    Nat.card (Sylow p G) ∣ q := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hPcard : Nat.card P = p := card_sylow_eq_prime hp hq hne hcard P
  have hindex : P.1.index = q := by
    have hmul := Subgroup.card_mul_index P.1
    rw [hPcard, hcard] at hmul
    exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
  have hdvd_idx : Nat.card (Sylow p G) ∣ P.1.index := by
    rw [Sylow.card_eq_card_quotient_normalizer P]
    have hle : P.1 ≤ Subgroup.normalizer (P.1 : Set G) := Subgroup.le_normalizer
    exact Subgroup.index_dvd_of_le hle
  rwa [hindex] at hdvd_idx

private lemma isCyclic_of_card_pq {G : Type} [Group G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (hndvd : ¬ (p ∣ q - 1))
    (hcard : Nat.card G = p * q) : IsCyclic G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact mul_ne_zero hp.ne_zero hq.ne_zero)
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hne : p ≠ q := ne_of_lt hlt
  have hne' : q ≠ p := ne_of_gt hlt
  have hnq_dvd : Nat.card (Sylow q G) ∣ p :=
    sylow_dvd_other_prime hq hp hne' (by rw [hcard, mul_comm])
  have hnq_mod : Nat.card (Sylow q G) ≡ 1 [MOD q] := card_sylow_modEq_one q G
  have hnq_one : Nat.card (Sylow q G) = 1 := by
    rcases hp.eq_one_or_self_of_dvd _ hnq_dvd with h1 | hp'
    · exact h1
    · exfalso
      rw [hp'] at hnq_mod
      have hlt_q : p % q = p := Nat.mod_eq_of_lt hlt
      have h1_q : 1 % q = 1 := Nat.mod_eq_of_lt hq.one_lt
      have hp1 : p = 1 := by
        change p % q = 1 % q at hnq_mod
        rw [hlt_q, h1_q] at hnq_mod
        exact hnq_mod
      exact hp.ne_one hp1
  have hnp_dvd : Nat.card (Sylow p G) ∣ q := sylow_dvd_other_prime hp hq hne hcard
  have hnp_mod : Nat.card (Sylow p G) ≡ 1 [MOD p] := card_sylow_modEq_one p G
  have hnp_one : Nat.card (Sylow p G) = 1 := by
    rcases hq.eq_one_or_self_of_dvd _ hnp_dvd with h1 | hq'
    · exact h1
    · exfalso
      rw [hq'] at hnp_mod
      have hdvd : p ∣ q - 1 := by
        rw [← Nat.modEq_zero_iff_dvd]
        have h1le : 1 ≤ q := hq.one_lt.le
        have := (Nat.modEq_iff_dvd' h1le).mp hnp_mod.symm
        exact Nat.modEq_zero_iff_dvd.mpr this
      exact hndvd hdvd
  have : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp hnp_one.le
  have : Subsingleton (Sylow q G) := Finite.card_le_one_iff_subsingleton.mp hnq_one.le
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  obtain ⟨Q⟩ : Nonempty (Sylow q G) := inferInstance
  have hPnorm : P.1.Normal := Sylow.normal_of_subsingleton P
  have hQnorm : Q.1.Normal := Sylow.normal_of_subsingleton Q
  have hPcard : Nat.card P = p := card_sylow_eq_prime hp hq hne hcard P
  have hQcard : Nat.card Q = q := card_sylow_eq_prime hq hp hne' (by rw [hcard, mul_comm]) Q
  have hPcyc : IsCyclic P := isCyclic_of_prime_card hPcard
  have hQcyc : IsCyclic Q := isCyclic_of_prime_card hQcard
  obtain ⟨x, hx⟩ := hPcyc.exists_generator
  obtain ⟨y, hy⟩ := hQcyc.exists_generator
  have hx_ord : orderOf (x : G) = p := by
    rw [Subgroup.orderOf_coe]
    have hgen : orderOf x = Nat.card P := orderOf_eq_card_of_forall_mem_zpowers hx
    rw [hgen, hPcard]
  have hy_ord : orderOf (y : G) = q := by
    rw [Subgroup.orderOf_coe]
    have hgen : orderOf y = Nat.card Q := orderOf_eq_card_of_forall_mem_zpowers hy
    rw [hgen, hQcard]
  have hdisj : P.1 ⊓ Q.1 = ⊥ := by
    rw [eq_bot_iff]
    intro g ⟨hgP, hgQ⟩
    have hdP : orderOf g ∣ p := by
      have := orderOf_dvd_natCard (⟨g, hgP⟩ : P.1)
      rwa [← Subgroup.orderOf_coe, hPcard] at this
    have hdQ : orderOf g ∣ q := by
      have := orderOf_dvd_natCard (⟨g, hgQ⟩ : Q.1)
      rwa [← Subgroup.orderOf_coe, hQcard] at this
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
    have hord1 : orderOf g = 1 := Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdP hdQ)
    exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp hord1)
  have hcomm : Commute (x : G) (y : G) := by
    have hmemP : (x : G) * (y : G) * (x : G)⁻¹ * (y : G)⁻¹ ∈ P.1 := by
      have h1 : (y : G) * (x : G)⁻¹ * (y : G)⁻¹ ∈ P.1 := hPnorm.conj_mem _ (P.1.inv_mem x.2) y
      have h2 := P.1.mul_mem x.2 h1
      simpa only [mul_assoc] using h2
    have hmemQ : (x : G) * (y : G) * (x : G)⁻¹ * (y : G)⁻¹ ∈ Q.1 := by
      have h1 : (x : G) * (y : G) * (x : G)⁻¹ ∈ Q.1 := hQnorm.conj_mem _ y.2 x
      exact Q.1.mul_mem h1 (Q.1.inv_mem y.2)
    have hbot : (x : G) * (y : G) * (x : G)⁻¹ * (y : G)⁻¹ = 1 := by
      have : (x : G) * (y : G) * (x : G)⁻¹ * (y : G)⁻¹ ∈ (⊥ : Subgroup G) :=
        hdisj ▸ ⟨hmemP, hmemQ⟩
      exact Subgroup.mem_bot.mp this
    show (x : G) * (y : G) = (y : G) * (x : G)
    calc (x : G) * (y : G)
        = (x : G) * (y : G) * (x : G)⁻¹ * (y : G)⁻¹ * ((y : G) * (x : G)) := by group
      _ = 1 * ((y : G) * (x : G)) := by rw [hbot]
      _ = (y : G) * (x : G) := one_mul _
  have hcop : Nat.Coprime (orderOf (x : G)) (orderOf (y : G)) := by
    rw [hx_ord, hy_ord]
    exact (Nat.coprime_primes hp hq).mpr hne
  have hxy_ord : orderOf ((x : G) * (y : G)) = Nat.card G := by
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hx_ord, hy_ord, hcard]
  exact isCyclic_of_orderOf_eq_card ((x : G) * (y : G)) hxy_ord

private theorem main_proof :
    (∀ (p q : ℕ), p.Prime → q.Prime → p < q → ¬ (p ∣ q - 1) →
      (∀ (G : Type) [Group G], Nat.card G = p * q → IsCyclic G) ∧
      (∀ (G H : Type) [Group G] [Group H],
        Nat.card G = p * q → Nat.card H = p * q → Nonempty (G ≃* H))) ∧
    (¬ Nat.Prime 15 ∧
      ∀ (G H : Type) [Group G] [Group H],
        Nat.card G = 15 → Nat.card H = 15 → Nonempty (G ≃* H)) := by
  have hgen : ∀ (p q : ℕ), p.Prime → q.Prime → p < q → ¬ (p ∣ q - 1) →
      (∀ (G : Type) [Group G], Nat.card G = p * q → IsCyclic G) ∧
      (∀ (G H : Type) [Group G] [Group H],
        Nat.card G = p * q → Nat.card H = p * q → Nonempty (G ≃* H)) := by
    intro p q hp hq hlt hndvd
    refine ⟨fun G _ hG => isCyclic_of_card_pq hp hq hlt hndvd hG, ?_⟩
    intro G H _ _ hG hH
    have hGc : IsCyclic G := isCyclic_of_card_pq hp hq hlt hndvd hG
    have hHc : IsCyclic H := isCyclic_of_card_pq hp hq hlt hndvd hH
    let eG : Multiplicative (ZMod (p * q)) ≃* G := hG ▸ zmodCyclicMulEquiv hGc
    let eH : Multiplicative (ZMod (p * q)) ≃* H := hH ▸ zmodCyclicMulEquiv hHc
    exact ⟨eG.symm.trans eH⟩
  refine ⟨hgen, by decide, ?_⟩
  intro G H _ _ hG hH
  exact (hgen 3 5 (by decide) (by decide) (by decide) (by decide)).2 G H hG hH

end MO262598Proof

theorem OMA.solution : type_of% @OMA.S_mo_262598.main := MO262598Proof.main_proof

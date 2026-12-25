import OMAStatements.S_mo_336939
import Mathlib

open OMA.S_mo_336939

namespace OMAMo336939Proof

private lemma signInv_coeff (k : Type) [Field k] (p : MvPolynomial (Fin 2) k) (d : Fin 2 →₀ ℕ) :
    (signInv k p).coeff d = (-1 : k) ^ (d 0 + d 1) * p.coeff d := by
  induction p using MvPolynomial.induction_on' with
  | add a b iha ihb => simp only [map_add, MvPolynomial.coeff_add, iha, ihb, mul_add]
  | monomial m r =>
    simp only [signInv, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    have hprod : (∏ i ∈ m.support, (-(MvPolynomial.X i : MvPolynomial (Fin 2) k)) ^ m i) =
        MvPolynomial.C ((-1 : k) ^ (m 0 + m 1)) * MvPolynomial.monomial m 1 := by
      have hm : (∏ i : Fin 2, (-(MvPolynomial.X i : MvPolynomial (Fin 2) k)) ^ m i) =
          MvPolynomial.C ((-1 : k) ^ (m 0 + m 1)) * MvPolynomial.monomial m 1 := by
        rw [Fin.prod_univ_two,
          show (-(MvPolynomial.X 0 : MvPolynomial (Fin 2) k)) = MvPolynomial.C (-1) * MvPolynomial.X 0 by simp,
          show (-(MvPolynomial.X 1 : MvPolynomial (Fin 2) k)) = MvPolynomial.C (-1) * MvPolynomial.X 1 by simp,
          mul_pow, mul_pow,
          mul_mul_mul_comm,
          ← pow_add, ← map_pow,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul, mul_one]
        have hm_eq : Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single (1 : Fin 2) (m 1) = m := by
          ext i; fin_cases i <;> simp
        change MvPolynomial.C ((-1 : k) ^ (m 0 + m 1)) * MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (m 0) + Finsupp.single (1 : Fin 2) (m 1)) 1 = _
        rw [hm_eq]
      have hsup : ∏ i ∈ m.support, (-(MvPolynomial.X i : MvPolynomial (Fin 2) k)) ^ m i =
          ∏ i : Fin 2, (-(MvPolynomial.X i : MvPolynomial (Fin 2) k)) ^ m i :=
        Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
          have : m i = 0 := Finsupp.notMem_support_iff.mp hi; simp [this]
      exact hsup.trans hm
    rw [show m.prod (fun i n => (-(MvPolynomial.X i : MvPolynomial (Fin 2) k)) ^ n) =
        ∏ i ∈ m.support, (-(MvPolynomial.X i : MvPolynomial (Fin 2) k)) ^ m i from rfl, hprod]
    rw [show MvPolynomial.C r * (MvPolynomial.C ((-1 : k) ^ (m 0 + m 1)) * MvPolynomial.monomial m 1) =
        MvPolynomial.monomial m ((-1 : k) ^ (m 0 + m 1) * r) by
      rw [← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial, mul_one, mul_comm]]
    simp only [MvPolynomial.coeff_monomial]
    by_cases hmd : m = d
    · subst hmd; simp
    · simp [hmd]

private lemma a1_rel (k : Type) [Field k] : a1Gen k 0 * a1Gen k 1 = a1Gen k 2 ^ 2 := by
  apply sub_eq_zero.mp
  have : a1Gen k 0 * a1Gen k 1 - a1Gen k 2 ^ 2 =
      Ideal.Quotient.mk (a1Ideal k) (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2) := by
    simp [a1Gen]
  rw [this, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

set_option maxHeartbeats 400000 in
private lemma a1_iso_even (k : Type) [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ e : A1Ring k ≃ₐ[k] evenPoly k,
      (e (a1Gen k 0)).val = MvPolynomial.X 0 ^ 2 ∧
      (e (a1Gen k 1)).val = MvPolynomial.X 1 ^ 2 ∧
      (e (a1Gen k 2)).val = MvPolynomial.X 0 * MvPolynomial.X 1 ∧
      ∀ p : MvPolynomial (Fin 2) k, p ∈ evenPoly k ↔ ∀ d : Fin 2 →₀ ℕ, Odd (d 0 + d 1) → p.coeff d = 0 := by
  let u : MvPolynomial (Fin 2) k := MvPolynomial.X 0
  let v : MvPolynomial (Fin 2) k := MvPolynomial.X 1
  have heven_iff : ∀ p : MvPolynomial (Fin 2) k, p ∈ evenPoly k ↔ ∀ d : Fin 2 →₀ ℕ, Odd (d 0 + d 1) → p.coeff d = 0 := by
    intro p; constructor
    · intro hp d hodd
      have hc := congr_arg (fun q : MvPolynomial (Fin 2) k => q.coeff d) hp
      rw [signInv_coeff, hodd.neg_one_pow] at hc
      have : (2 : k) * p.coeff d = 0 := by linear_combination -hc
      exact (mul_eq_zero.mp this).resolve_left h2
    · intro hall; ext d; rw [signInv_coeff]
      by_cases he : Even (d 0 + d 1)
      · rw [he.neg_one_pow, one_mul]
      · rw [hall d (Nat.not_even_iff_odd.mp he), mul_zero]
  -- Map f : MvPolynomial (Fin 3) k →ₐ[k] evenPoly k sending x ↦ u^2, y ↦ v^2, z ↦ u*v
  have hu2_mem : u ^ 2 ∈ evenPoly k := by
    show signInv k (u ^ 2) = u ^ 2; simp [signInv, u]
  have hv2_mem : v ^ 2 ∈ evenPoly k := by
    show signInv k (v ^ 2) = v ^ 2; simp [signInv, v]
  have huv_mem : u * v ∈ evenPoly k := by
    show signInv k (u * v) = u * v; simp [signInv, u, v]
  let f : MvPolynomial (Fin 3) k →ₐ[k] evenPoly k := MvPolynomial.aeval fun i : Fin 3 =>
    match i with | 0 => ⟨u ^ 2, hu2_mem⟩ | 1 => ⟨v ^ 2, hv2_mem⟩ | 2 => ⟨u * v, huv_mem⟩
  have hf_rel : a1Ideal k ≤ RingHom.ker f.toRingHom := by
    change Ideal.span _ ≤ _; rw [Ideal.span_le]
    intro p hp; rw [Set.mem_singleton_iff.mp hp]
    show f (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2) = 0
    apply Subtype.ext; simp only [f, map_sub, map_mul, map_pow, MvPolynomial.aeval_X,
      Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_zero, u, v]
    ring
  let eHom : A1Ring k →ₐ[k] evenPoly k := Ideal.Quotient.liftₐ (a1Ideal k) f hf_rel
  have he0 : (eHom (a1Gen k 0)).val = u ^ 2 := by
    change (f (MvPolynomial.X 0)).val = u ^ 2; simp [f, u]
  have he1 : (eHom (a1Gen k 1)).val = v ^ 2 := by
    change (f (MvPolynomial.X 1)).val = v ^ 2; simp [f, v]
  have he2 : (eHom (a1Gen k 2)).val = u * v := by
    change (f (MvPolynomial.X 2)).val = u * v; simp [f, u, v]
  have hrel_a1 : a1Gen k 0 * a1Gen k 1 = a1Gen k 2 ^ 2 := by
    apply sub_eq_zero.mp
    have : a1Gen k 0 * a1Gen k 1 - a1Gen k 2 ^ 2 =
        Ideal.Quotient.mk (a1Ideal k) (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 ^ 2) := by
      simp [a1Gen]
    rw [this, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have he_surj : Function.Surjective eHom := by
    rintro ⟨p, hp⟩
    have hmon : ∀ d : Fin 2 →₀ ℕ, Even (d 0 + d 1) →
        ∃ r : A1Ring k, (eHom r).val = MvPolynomial.monomial d 1 := by
      intro d hd
      by_cases h0 : Even (d 0)
      · have h1 : Even (d 1) := (Nat.even_add.mp hd).mp h0
        obtain ⟨a, ha⟩ := h0; obtain ⟨b, hb⟩ := h1
        refine ⟨a1Gen k 0 ^ a * a1Gen k 1 ^ b, ?_⟩
        rw [map_mul, map_pow, map_pow]
        change (eHom (a1Gen k 0)).val ^ a * (eHom (a1Gen k 1)).val ^ b = _
        rw [he0, he1, ← pow_mul, ← pow_mul, show 2 * a = d 0 by omega, show 2 * b = d 1 by omega,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
        congr 2; ext i; fin_cases i <;> simp
      · have h1 : Odd (d 1) := Nat.not_even_iff_odd.mp (fun h => h0 ((Nat.even_add.mp hd).mpr h))
        obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.mp h0; obtain ⟨b, hb⟩ := h1
        refine ⟨a1Gen k 0 ^ a * a1Gen k 1 ^ b * a1Gen k 2, ?_⟩
        rw [map_mul, map_mul, map_pow, map_pow]
        change (eHom (a1Gen k 0)).val ^ a * (eHom (a1Gen k 1)).val ^ b * (eHom (a1Gen k 2)).val = _
        rw [he0, he1, he2, ← pow_mul, ← pow_mul,
          show (u ^ (2 * a) * v ^ (2 * b)) * (u * v) = u ^ (d 0) * v ^ (d 1) by
            rw [show d 0 = 2 * a + 1 by omega, show d 1 = 2 * b + 1 by omega, pow_succ, pow_succ]; ring,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
        congr 2; ext i; fin_cases i <;> simp
    have hsum := p.as_sum
    have hterm : ∀ d ∈ p.support, ∃ r : A1Ring k, (eHom r).val = MvPolynomial.monomial d (p.coeff d) := by
      intro d hd
      have hev : Even (d 0 + d 1) := by
        by_contra ho
        exact MvPolynomial.mem_support_iff.mp hd ((heven_iff p).mp hp d (Nat.not_even_iff_odd.mp ho))
      obtain ⟨r, hr⟩ := hmon d hev
      refine ⟨algebraMap k (A1Ring k) (p.coeff d) * r, ?_⟩
      rw [map_mul, AlgHom.commutes]
      change MvPolynomial.C (p.coeff d) * (eHom r).val = _
      rw [hr, MvPolynomial.C_mul_monomial, mul_one]
    choose g hg using fun d : p.support => hterm d.val d.prop
    refine ⟨∑ d : p.support, g d, Subtype.ext ?_⟩
    rw [map_sum]
    have hval_sum : (∑ d : p.support, eHom (g d)).val = ∑ d : p.support, (eHom (g d)).val :=
      AddSubmonoidClass.coe_finsetSum _ _
    rw [hval_sum]; simp_rw [hg]
    rw [Finset.sum_coe_sort p.support (fun d => MvPolynomial.monomial d (p.coeff d))]
    exact hsum.symm
  -- Reduce every element of A1Ring k to a_0 + a_1 z where a_0, a_1 ∈ k[x, y] to prove injectivity!
  have he_inj : Function.Injective eHom := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hred : ∀ q : MvPolynomial (Fin 3) k, ∃ (a b : MvPolynomial (Fin 2) k),
        Ideal.Quotient.mk (a1Ideal k) q =
          Ideal.Quotient.mk (a1Ideal k) (MvPolynomial.rename (Fin.castLE (by decide : 2 ≤ 3)) a +
            MvPolynomial.rename (Fin.castLE (by decide : 2 ≤ 3)) b * MvPolynomial.X 2) := by
      intro q
      induction q using MvPolynomial.induction_on' with
      | add q1 q2 ih1 ih2 =>
        obtain ⟨a1, b1, h1⟩ := ih1; obtain ⟨a2, b2, h2⟩ := ih2
        refine ⟨a1 + a2, b1 + b2, ?_⟩
        rw [map_add, h1, h2, ← map_add]
        congr 1; simp only [map_add]; ring
      | monomial m c =>
        have hstep : ∀ n : ℕ, ∃ (a b : MvPolynomial (Fin 2) k),
            Ideal.Quotient.mk (a1Ideal k) (MvPolynomial.X 2 ^ n) =
              Ideal.Quotient.mk (a1Ideal k) (MvPolynomial.rename (Fin.castLE (by decide)) a +
                MvPolynomial.rename (Fin.castLE (by decide)) b * MvPolynomial.X 2) := by
          intro n
          induction n with
          | zero => exact ⟨1, 0, by simp⟩
          | succ n ih =>
            obtain ⟨a, b, h⟩ := ih
            refine ⟨b * (MvPolynomial.X 0 * MvPolynomial.X 1), a, ?_⟩
            rw [pow_succ, map_mul, h, ← map_mul]
            have hrel' : a1Gen k 2 * a1Gen k 2 = a1Gen k 0 * a1Gen k 1 := by
              rw [← sq, hrel_a1]
            simp only [map_add, map_mul, AlgHom.commutes, MvPolynomial.rename_X,
              Fin.castLE_mk, Fin.zero_eta, Fin.mk_one]
            calc (Ideal.Quotient.mk (a1Ideal k) (MvPolynomial.rename _ a) +
                    Ideal.Quotient.mk (a1Ideal k) (MvPolynomial.rename _ b) * a1Gen k 2) * a1Gen k 2
                = Ideal.Quotient.mk (a1Ideal k) (MvPolynomial.rename _ a) * a1Gen k 2 +
                  Ideal.Quotient.mk (a1Ideal k) (MvPolynomial.rename _ b) * (a1Gen k 2 * a1Gen k 2) := by ring
              _ = Ideal.Quotient.mk (a1Ideal k) (MvPolynomial.rename _ b) * (a1Gen k 0 * a1Gen k 1) +
                  Ideal.Quotient.mk (a1Ideal k) (MvPolynomial.rename _ a) * a1Gen k 2 := by rw [hrel']; ring
              _ = _ := by simp [a1Gen]
        obtain ⟨a, b, hab⟩ := hstep (m 2)
        have hfac : MvPolynomial.monomial m c =
            MvPolynomial.rename (Fin.castLE (by decide : 2 ≤ 3)) (MvPolynomial.C c * MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1) *
              MvPolynomial.X 2 ^ m 2 := by
          simp only [map_mul, map_pow, MvPolynomial.rename_C, MvPolynomial.rename_X,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul, mul_one,
            MvPolynomial.rename_monomial, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
          have hm : Finsupp.single (0 : Fin 3) (m 0) + Finsupp.single (1 : Fin 3) (m 1) + Finsupp.single (2 : Fin 3) (m 2) = m := by
            ext i; fin_cases i <;> simp
          exact congr_arg (fun d => MvPolynomial.monomial d c) hm.symm
        refine ⟨MvPolynomial.C c * MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * a,
                MvPolynomial.C c * MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * b, ?_⟩
        rw [hfac, map_mul, hab, ← map_mul]
        congr 1; simp only [map_mul]; ring
    obtain ⟨a, b, hab⟩ := hred p
    rw [hab] at hr ⊢
    have hev : (MvPolynomial.aeval (fun i : Fin 2 => match i with | 0 => u ^ 2 | 1 => v ^ 2) a) +
        (MvPolynomial.aeval (fun i : Fin 2 => match i with | 0 => u ^ 2 | 1 => v ^ 2) b) * (u * v) = 0 := by
      have h0 := congr_arg Subtype.val hr
      change (f (MvPolynomial.rename (Fin.castLE (by decide)) a +
        MvPolynomial.rename (Fin.castLE (by decide)) b * MvPolynomial.X 2)).val = 0 at h0
      simp only [map_add, map_mul, Subalgebra.coe_add, Subalgebra.coe_mul] at h0
      have hren : ∀ q : MvPolynomial (Fin 2) k,
          (f (MvPolynomial.rename (Fin.castLE (by decide)) q)).val =
          MvPolynomial.aeval (fun i : Fin 2 => match i with | 0 => u ^ 2 | 1 => v ^ 2) q := by
        intro q
        change (evenPoly k).val.comp (f.comp (MvPolynomial.rename (Fin.castLE (by decide)))) q = _
        have heq : (evenPoly k).val.comp (f.comp (MvPolynomial.rename (Fin.castLE (by decide)))) =
            MvPolynomial.aeval (fun i : Fin 2 => match i with | 0 => u ^ 2 | 1 => v ^ 2) := by
          apply MvPolynomial.algHom_ext; intro i; fin_cases i
          · simp [f, u, Fin.castLE]
          · simp [f, v, Fin.castLE]
        exact AlgHom.congr_fun heq q
      rw [hren a, hren b, show (f (MvPolynomial.X 2)).val = u * v by simp [f, u, v]] at h0
      exact h0
    have hsymm : ∀ (g : Fin 2 → ℕ) (i : Fin 2), (Finsupp.equivFunOnFinite.symm g) i = g i := fun _ _ => rfl
    have ha_coeff : ∀ (q : MvPolynomial (Fin 2) k) (d : Fin 2 →₀ ℕ),
        (MvPolynomial.aeval (fun i : Fin 2 => match i with | 0 => u ^ 2 | 1 => v ^ 2) q).coeff d =
          if Even (d 0) ∧ Even (d 1) then q.coeff (Finsupp.equivFunOnFinite.symm fun i => d i / 2) else 0 := by
      intro q d
      induction q using MvPolynomial.induction_on' with
      | add p1 p2 ih1 ih2 =>
        rw [map_add, MvPolynomial.coeff_add, ih1, ih2, MvPolynomial.coeff_add]
        split_ifs <;> simp
      | monomial m r =>
        rw [MvPolynomial.aeval_monomial]
        have hval : (MvPolynomial.C r * m.prod (fun i n => (match i with | 0 => u ^ 2 | 1 => v ^ 2) ^ n)) =
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => 2 * m i) r := by
          rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Fin.prod_univ_two, ← pow_mul, ← pow_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul, mul_one, MvPolynomial.C_mul_monomial, mul_one]
          have hm_eq : Finsupp.single (0 : Fin 2) (2 * m 0) + Finsupp.single (1 : Fin 2) (2 * m 1) = Finsupp.equivFunOnFinite.symm fun i => 2 * m i := by
            ext i; fin_cases i <;> simp [hsymm]
          rw [hm_eq]
        rw [MvPolynomial.algebraMap_eq, hval, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        by_cases h1 : Even (d 0) ∧ Even (d 1)
        · rw [if_pos h1]
          have hiff : (Finsupp.equivFunOnFinite.symm fun i => 2 * m i) = d ↔
              m = (Finsupp.equivFunOnFinite.symm fun i => d i / 2) := by
            rcases h1 with ⟨⟨p0, hp0⟩, ⟨p1, hp1⟩⟩
            constructor <;> intro he <;> ext i <;> have hi := congr_arg (fun t => t i) he <;>
              fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, hsymm] at hi ⊢ <;> omega
          by_cases hm : m = Finsupp.equivFunOnFinite.symm fun i => d i / 2
          · rw [if_pos (hiff.mpr hm), if_pos hm]
          · rw [if_neg (mt hiff.mp hm), if_neg hm]
        · rw [if_neg h1, if_neg]; intro hm; apply h1; subst hm
          exact ⟨⟨m 0, by rw [hsymm]; ring⟩, ⟨m 1, by rw [hsymm]; ring⟩⟩
    have hb_coeff_gen : ∀ (q : MvPolynomial (Fin 2) k) (d : Fin 2 →₀ ℕ),
        (MvPolynomial.aeval (fun i : Fin 2 => match i with | 0 => u ^ 2 | 1 => v ^ 2) q * (u * v)).coeff d =
          if Odd (d 0) ∧ Odd (d 1) then q.coeff (Finsupp.equivFunOnFinite.symm fun i => d i / 2) else 0 := by
      intro q d
      induction q using MvPolynomial.induction_on' with
      | add p1 p2 ih1 ih2 =>
        rw [map_add, add_mul, MvPolynomial.coeff_add, ih1, ih2, MvPolynomial.coeff_add]
        split_ifs <;> simp
      | monomial m r =>
        rw [MvPolynomial.aeval_monomial]
        have hval : (MvPolynomial.C r * m.prod (fun i n => (match i with | 0 => u ^ 2 | 1 => v ^ 2) ^ n)) * (u * v) =
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => 2 * m i + 1) r := by
          rw [Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
            Fin.prod_univ_two, ← pow_mul, ← pow_mul,
            show (MvPolynomial.C r * (u ^ (2 * m 0) * v ^ (2 * m 1))) * (u * v) =
              MvPolynomial.C r * (u ^ (2 * m 0 + 1) * v ^ (2 * m 1 + 1)) by rw [pow_succ, pow_succ]; ring,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul, mul_one, MvPolynomial.C_mul_monomial, mul_one]
          have hm_eq : Finsupp.single (0 : Fin 2) (2 * m 0 + 1) + Finsupp.single (1 : Fin 2) (2 * m 1 + 1) = Finsupp.equivFunOnFinite.symm fun i => 2 * m i + 1 := by
            ext i; fin_cases i <;> simp [hsymm]
          rw [hm_eq]
        rw [MvPolynomial.algebraMap_eq, hval, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        by_cases h1 : Odd (d 0) ∧ Odd (d 1)
        · rw [if_pos h1]
          have hiff : (Finsupp.equivFunOnFinite.symm fun i => 2 * m i + 1) = d ↔
              m = (Finsupp.equivFunOnFinite.symm fun i => d i / 2) := by
            rcases h1 with ⟨⟨p0, hp0⟩, ⟨p1, hp1⟩⟩
            constructor <;> intro he <;> ext i <;> have hi := congr_arg (fun t => t i) he <;>
              fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, hsymm] at hi ⊢ <;> omega
          by_cases hm : m = Finsupp.equivFunOnFinite.symm fun i => d i / 2
          · rw [if_pos (hiff.mpr hm), if_pos hm]
          · rw [if_neg (mt hiff.mp hm), if_neg hm]
        · rw [if_neg h1, if_neg]; intro hm; apply h1; subst hm
          exact ⟨⟨m 0, by rw [hsymm]⟩, ⟨m 1, by rw [hsymm]⟩⟩
    have hb_coeff := hb_coeff_gen b
    have ha0 : a = 0 := by
      ext m
      let d : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => 2 * m i
      have hc := congr_arg (fun q : MvPolynomial (Fin 2) k => q.coeff d) hev
      rw [MvPolynomial.coeff_add, ha_coeff a d, hb_coeff d, MvPolynomial.coeff_zero] at hc
      have hev_d : Even (d 0) ∧ Even (d 1) := ⟨⟨m 0, by simp only [d, hsymm]; ring⟩, ⟨m 1, by simp only [d, hsymm]; ring⟩⟩
      have hnodd : ¬ (Odd (d 0) ∧ Odd (d 1)) := fun ⟨ho, _⟩ => (Nat.not_odd_iff_even.mpr hev_d.1) ho
      rw [if_pos hev_d, if_neg hnodd, add_zero] at hc
      have hdm : (Finsupp.equivFunOnFinite.symm fun i => d i / 2) = m := by
        ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, d, hsymm] <;> omega
      simpa [hdm] using hc
    have hb0 : b = 0 := by
      ext m
      let d : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => 2 * m i + 1
      have hc := congr_arg (fun q : MvPolynomial (Fin 2) k => q.coeff d) hev
      rw [MvPolynomial.coeff_add, ha_coeff a d, hb_coeff d, MvPolynomial.coeff_zero] at hc
      have hodd_d : Odd (d 0) ∧ Odd (d 1) := ⟨⟨m 0, by simp only [d, hsymm]⟩, ⟨m 1, by simp only [d, hsymm]⟩⟩
      have hnev : ¬ (Even (d 0) ∧ Even (d 1)) := fun ⟨he, _⟩ => (Nat.not_even_iff_odd.mpr hodd_d.1) he
      rw [if_neg hnev, if_pos hodd_d, zero_add] at hc
      have hdm : (Finsupp.equivFunOnFinite.symm fun i => d i / 2) = m := by
        ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, d, hsymm] <;> omega
      simpa [hdm] using hc
    simp [ha0, hb0]
  let e : A1Ring k ≃ₐ[k] evenPoly k := AlgEquiv.ofBijective eHom ⟨he_inj, he_surj⟩
  exact ⟨e, he0, he1, he2, heven_iff⟩

private lemma a1_not_ufd (k : Type) [Field k] (e : A1Ring k ≃ₐ[k] evenPoly k)
    (he0' : (e (a1Gen k 0)).val = MvPolynomial.X 0 ^ 2)
    (he1' : (e (a1Gen k 1)).val = MvPolynomial.X 1 ^ 2)
    (he2' : (e (a1Gen k 2)).val = MvPolynomial.X 0 * MvPolynomial.X 1)
    (heven_iff : ∀ p : MvPolynomial (Fin 2) k, p ∈ evenPoly k ↔ ∀ d : Fin 2 →₀ ℕ, Odd (d 0 + d 1) → p.coeff d = 0) :
    IsDomain (A1Ring k) ∧
    (let x := a1Gen k 0; let y := a1Gen k 1; let z := a1Gen k 2
     Irreducible x ∧ Irreducible y ∧ Irreducible z ∧ x * y = z * z ∧ ¬ (x ∣ z) ∧
     ¬ (UniqueFactorizationMonoid (A1Ring k))) := by
  let u : MvPolynomial (Fin 2) k := MvPolynomial.X 0
  let v : MvPolynomial (Fin 2) k := MvPolynomial.X 1
  have hrel_a1 : a1Gen k 0 * a1Gen k 1 = a1Gen k 2 ^ 2 := a1_rel k
  haveI hdom : IsDomain (A1Ring k) := Function.Injective.isDomain e.toRingHom e.injective
  -- Helper: total degree of nonzero elements of evenPoly k is even, and units have degree 0!
  have hdeg_even : ∀ p : MvPolynomial (Fin 2) k, p ∈ evenPoly k → ∀ d ∈ p.support, Even (d 0 + d 1) := fun p hp d hd => by
    by_contra h; exact MvPolynomial.mem_support_iff.mp hd ((heven_iff p).mp hp d (Nat.not_even_iff_odd.mp h))
  have hno_deg1 : ∀ p : MvPolynomial (Fin 2) k, p ∈ evenPoly k → ∀ d : Fin 2 →₀ ℕ, d 0 + d 1 = 1 → p.coeff d = 0 :=
    fun p hp d hd => (heven_iff p).mp hp d (by rw [hd]; decide)
  have hunit_const : ∀ r : evenPoly k, IsUnit r → r.val.coeff 0 ≠ 0 := by
    rintro r ⟨⟨r', s', hrs, _⟩, rfl⟩
    have hrs' : r'.val * s'.val = 1 := congr_arg Subtype.val hrs
    have hev : ∀ p : MvPolynomial (Fin 2) k, MvPolynomial.eval (fun _ : Fin 2 => (0 : k)) p = p.coeff 0 := fun p => by
      induction p using MvPolynomial.induction_on' with
      | add p q hp hq => rw [map_add, hp, hq, MvPolynomial.coeff_add]
      | monomial d c =>
        simp only [MvPolynomial.eval_monomial, MvPolynomial.coeff_monomial]
        by_cases hd : d = 0
        · subst hd; simp
        · rw [if_neg hd]
          have hpos : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
            by_contra h; push Not at h; apply hd; ext i; fin_cases i <;> simp [h]
          rcases hpos with h0 | h1
          · rw [Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
              Fin.prod_univ_two, zero_pow h0, zero_mul, mul_zero]
          · rw [Finsupp.prod_of_support_subset d (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
              Fin.prod_univ_two, zero_pow h1, mul_zero, mul_zero]
    have hc := congr_arg (MvPolynomial.eval (fun _ : Fin 2 => (0 : k))) hrs'
    rw [map_mul, map_one, hev, hev] at hc
    exact left_ne_zero_of_mul (by rw [hc]; exact one_ne_zero)
  have hirr_deg2 : ∀ g : evenPoly k, g.val ≠ 0 →
      (∀ d ∈ g.val.support, d 0 + d 1 = 2) → Irreducible g := by
    intro g hgne hgdeg
    refine ⟨?_, ?_⟩
    · intro hu
      have h0 := hunit_const g hu
      have := hgdeg 0 (MvPolynomial.mem_support_iff.mpr h0); simp at this
    · intro a b hab
      -- Check totalDegree: totalDegree(g) = 2, and a, b ∈ evenPoly have even degrees
      have ha_ne : a.val ≠ 0 := fun h => hgne (by rw [hab]; change a.val * b.val = 0; simp [h])
      have hb_ne : b.val ≠ 0 := fun h => hgne (by rw [hab]; change a.val * b.val = 0; simp [h])
      have hg_td : g.val.totalDegree = 2 := by
        apply le_antisymm
        · rw [MvPolynomial.totalDegree]; refine Finset.sup_le fun d hd => ?_
          have := hgdeg d hd; rw [show d.sum (fun _ n => n) = d 0 + d 1 by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]]; omega
        · obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hgne
          have h2d := hgdeg d hd
          calc 2 = d.sum (fun _ n => n) := by
                rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]; omega
            _ ≤ g.val.totalDegree := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum (fun _ n => n)) hd
      have htd_mul : g.val.totalDegree = a.val.totalDegree + b.val.totalDegree := by
        rw [hab]; change (a.val * b.val).totalDegree = _
        exact MvPolynomial.totalDegree_mul_of_isDomain ha_ne hb_ne
      have htd_even : ∀ q : evenPoly k, q.val ≠ 0 → Even q.val.totalDegree := by
        intro q hqne
        obtain ⟨d, hd, hmax⟩ := Finset.exists_mem_eq_sup _ (MvPolynomial.support_nonempty.mpr hqne)
          (fun s : Fin 2 →₀ ℕ => s.sum (fun _ n => n))
        have heq : q.val.totalDegree = d 0 + d 1 := by
          change Finset.sup q.val.support (fun s => s.sum (fun _ n => n)) = _
          rw [hmax, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
        rw [heq]; exact hdeg_even q.val q.prop d hd
      have hconst_unit : ∀ q : evenPoly k, q.val ≠ 0 → q.val.totalDegree = 0 → IsUnit q := by
        intro q hqne hq0
        set c0 : k := q.val.coeff 0
        have hcoeff : q.val = MvPolynomial.C c0 :=
          MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hq0
        have hne0 : c0 ≠ 0 := fun h => hqne (by rw [hcoeff, h, map_zero])
        refine ⟨⟨q, ⟨MvPolynomial.C c0⁻¹, (evenPoly k).algebraMap_mem _⟩, ?_, ?_⟩, rfl⟩
        · apply Subtype.ext; show q.val * MvPolynomial.C c0⁻¹ = 1
          rw [hcoeff, ← map_mul, mul_inv_cancel₀ hne0, map_one]
        · apply Subtype.ext; show MvPolynomial.C c0⁻¹ * q.val = 1
          rw [hcoeff, ← map_mul, inv_mul_cancel₀ hne0, map_one]
      have ha_ev := htd_even a ha_ne
      have hb_ev := htd_even b hb_ne
      by_cases ha0 : a.val.totalDegree = 0
      · left; exact hconst_unit a ha_ne ha0
      · right; exact hconst_unit b hb_ne (by rcases ha_ev with ⟨pa, hpa⟩; rcases hb_ev with ⟨pb, hpb⟩; omega)
  have hirr_x : Irreducible (a1Gen k 0) := by
    rw [← MulEquiv.irreducible_iff e.toMulEquiv]
    refine hirr_deg2 (e (a1Gen k 0)) ?_ ?_
    · rw [he0']; exact pow_ne_zero 2 (MvPolynomial.X_ne_zero 0)
    · intro d hd; rw [he0', MvPolynomial.X_pow_eq_monomial] at hd
      have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd); subst this; simp
  have hirr_y : Irreducible (a1Gen k 1) := by
    rw [← MulEquiv.irreducible_iff e.toMulEquiv]
    refine hirr_deg2 (e (a1Gen k 1)) ?_ ?_
    · rw [he1']; exact pow_ne_zero 2 (MvPolynomial.X_ne_zero 1)
    · intro d hd; rw [he1', MvPolynomial.X_pow_eq_monomial] at hd
      have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd); subst this; simp
  have hirr_z : Irreducible (a1Gen k 2) := by
    rw [← MulEquiv.irreducible_iff e.toMulEquiv]
    refine hirr_deg2 (e (a1Gen k 2)) ?_ ?_
    · rw [he2']; exact mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)
    · intro d hd; rw [he2'] at hd; rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one] at hd
      have := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd); subst this; simp
  have hndvd : ¬ (a1Gen k 0 ∣ a1Gen k 2) := by
    rintro ⟨q, hq⟩
    have hval := congr_arg (fun r => (e r).val) hq
    rw [map_mul] at hval; change (e (a1Gen k 2)).val = (e (a1Gen k 0)).val * (e q).val at hval
    rw [he0', he2'] at hval
    -- Evaluate at (u=0, v=1): 0 = 0; differentiate/look at coeff of (1,1)!
    have hc := congr_arg (fun p : MvPolynomial (Fin 2) k => p.coeff (Finsupp.equivFunOnFinite.symm fun i => match i with | 0 => 1 | 1 => 1)) hval
    have hl : (u * v).coeff (Finsupp.equivFunOnFinite.symm fun i => match i with | 0 => 1 | 1 => 1) = 1 := by
      rw [show u * v = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => match i with | 0 => 1 | 1 => 1) 1 by
        dsimp only [u, v]; rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
        exact congr_arg (fun d => MvPolynomial.monomial d (1 : k)) (by
          ext i; change ((Finsupp.single (0 : Fin 2) (1 : ℕ) + Finsupp.single (1 : Fin 2) (1 : ℕ)) : Fin 2 →₀ ℕ) i = (match i with | 0 => 1 | 1 => 1)
          fin_cases i <;> simp)]
      simp
    have hr : (u ^ 2 * (e q).val).coeff (Finsupp.equivFunOnFinite.symm fun i => match i with | 0 => 1 | 1 => 1) = 0 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
      rw [if_neg]; intro hle
      have := hle 0; simp at this
    exact one_ne_zero (hl.symm.trans (hc.trans hr))
  have hnot_ufd : ¬ UniqueFactorizationMonoid (A1Ring k) := by
    intro hufd
    have hprime : Prime (a1Gen k 0) := (UniqueFactorizationMonoid.irreducible_iff_prime).mp hirr_x
    have hdvd : a1Gen k 0 ∣ a1Gen k 2 * a1Gen k 2 := ⟨a1Gen k 1, by rw [← sq, ← hrel_a1]⟩
    exact hndvd ((hprime.dvd_or_dvd hdvd).elim id id)
  exact ⟨hdom, hirr_x, hirr_y, hirr_z, by rw [← sq, hrel_a1], hndvd, hnot_ufd⟩

private noncomputable def a1Phi0 (k : Type) [Field k] : A1Ring k →ₐ[k] MvPolynomial (Fin 2) k :=
  Ideal.Quotient.liftₐ (a1Ideal k)
    (MvPolynomial.aeval fun i : Fin 3 =>
      match i with
      | 0 => MvPolynomial.X 0
      | 1 => MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2
      | 2 => MvPolynomial.X 0 * MvPolynomial.X 1)
    (by
      intro p hp; obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      simp only [map_mul, map_sub, map_pow, MvPolynomial.aeval_X]; ring)

private noncomputable def a1Phi1 (k : Type) [Field k] : A1Ring k →ₐ[k] MvPolynomial (Fin 2) k :=
  Ideal.Quotient.liftₐ (a1Ideal k)
    (MvPolynomial.aeval fun i : Fin 3 =>
      match i with
      | 0 => MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2
      | 1 => MvPolynomial.X 0
      | 2 => MvPolynomial.X 0 * MvPolynomial.X 1)
    (by
      intro p hp; obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      simp only [map_mul, map_sub, map_pow, MvPolynomial.aeval_X]; ring)

private lemma a1Phi0_0 (k : Type) [Field k] : a1Phi0 k (a1Gen k 0) = MvPolynomial.X 0 :=
  MvPolynomial.aeval_X _ 0
private lemma a1Phi0_1 (k : Type) [Field k] : a1Phi0 k (a1Gen k 1) = MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 :=
  MvPolynomial.aeval_X _ 1
private lemma a1Phi0_2 (k : Type) [Field k] : a1Phi0 k (a1Gen k 2) = MvPolynomial.X 0 * MvPolynomial.X 1 :=
  MvPolynomial.aeval_X _ 2
private lemma a1Phi1_0 (k : Type) [Field k] : a1Phi1 k (a1Gen k 0) = MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 :=
  MvPolynomial.aeval_X _ 0
private lemma a1Phi1_1 (k : Type) [Field k] : a1Phi1 k (a1Gen k 1) = MvPolynomial.X 0 :=
  MvPolynomial.aeval_X _ 1
private lemma a1Phi1_2 (k : Type) [Field k] : a1Phi1 k (a1Gen k 2) = MvPolynomial.X 0 * MvPolynomial.X 1 :=
  MvPolynomial.aeval_X _ 2

private lemma a1_inj_phi0 (k : Type) [Field k] (e : A1Ring k ≃ₐ[k] evenPoly k)
    (he0' : (e (a1Gen k 0)).val = MvPolynomial.X 0 ^ 2)
    (he1' : (e (a1Gen k 1)).val = MvPolynomial.X 1 ^ 2)
    (he2' : (e (a1Gen k 2)).val = MvPolynomial.X 0 * MvPolynomial.X 1) :
    Function.Injective (a1Phi0 k) := by
  let u : MvPolynomial (Fin 2) k := MvPolynomial.X 0
  let v : MvPolynomial (Fin 2) k := MvPolynomial.X 1
  let α : MvPolynomial (Fin 2) k →ₐ[k] Localization.Away u := MvPolynomial.aeval fun i : Fin 2 =>
    match i with | 0 => algebraMap (MvPolynomial (Fin 2) k) _ (u ^ 2) | 1 => algebraMap (MvPolynomial (Fin 2) k) _ v * IsLocalization.Away.invSelf u
  have hcomp : α.comp ((a1Phi0 k).comp e.symm.toAlgHom) = (IsScalarTower.toAlgHom k (MvPolynomial (Fin 2) k) (Localization.Away u)).comp (evenPoly k).val := by
    suffices h : α.comp (a1Phi0 k) = (IsScalarTower.toAlgHom k (MvPolynomial (Fin 2) k) (Localization.Away u)).comp ((evenPoly k).val.comp e.toAlgHom) by
      ext p; exact congr_arg (fun f : A1Ring k →ₐ[k] Localization.Away u => f (e.symm p)) h |>.trans (by simp)
    apply Ideal.Quotient.algHom_ext; apply MvPolynomial.algHom_ext; intro i
    have hu_inv : algebraMap (MvPolynomial (Fin 2) k) (Localization.Away u) u * IsLocalization.Away.invSelf u = 1 :=
      IsLocalization.Away.mul_invSelf u
    have hαu : α u = algebraMap (MvPolynomial (Fin 2) k) (Localization.Away u) (u ^ 2) := MvPolynomial.aeval_X _ 0
    have hαv : α v = algebraMap (MvPolynomial (Fin 2) k) (Localization.Away u) v * IsLocalization.Away.invSelf u := MvPolynomial.aeval_X _ 1
    fin_cases i
    · change α (a1Phi0 k (a1Gen k 0)) = algebraMap (MvPolynomial (Fin 2) k) _ (e (a1Gen k 0)).val
      rw [a1Phi0_0, he0', hαu]
    · change α (a1Phi0 k (a1Gen k 1)) = algebraMap (MvPolynomial (Fin 2) k) _ (e (a1Gen k 1)).val
      rw [a1Phi0_1, he1', map_mul, map_pow, hαu, hαv, mul_pow, map_pow]
      calc algebraMap (MvPolynomial (Fin 2) k) (Localization.Away u) u ^ 2 *
            (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away u) v ^ 2 * IsLocalization.Away.invSelf u ^ 2)
          = (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away u) u * IsLocalization.Away.invSelf u) ^ 2 *
            algebraMap (MvPolynomial (Fin 2) k) (Localization.Away u) v ^ 2 := by ring
        _ = algebraMap (MvPolynomial (Fin 2) k) (Localization.Away u) v ^ 2 := by rw [hu_inv, one_pow, one_mul]
        _ = algebraMap (MvPolynomial (Fin 2) k) (Localization.Away u) (MvPolynomial.X 1 ^ 2) := (map_pow _ _ _).symm
    · change α (a1Phi0 k (a1Gen k 2)) = algebraMap (MvPolynomial (Fin 2) k) _ (e (a1Gen k 2)).val
      rw [a1Phi0_2, he2', map_mul, hαu, hαv, map_pow]
      calc algebraMap (MvPolynomial (Fin 2) k) (Localization.Away u) u ^ 2 *
            (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away u) v * IsLocalization.Away.invSelf u)
          = (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away u) u * IsLocalization.Away.invSelf u) *
            (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away u) u *
             algebraMap (MvPolynomial (Fin 2) k) (Localization.Away u) v) := by ring
        _ = _ := by rw [hu_inv, one_mul, ← map_mul]
  intro r1 r2 hr
  have hα : α (a1Phi0 k r1) = α (a1Phi0 k r2) := congr_arg α hr
  have heq_loc : algebraMap (MvPolynomial (Fin 2) k) (Localization.Away u) (e r1).val = algebraMap (MvPolynomial (Fin 2) k) (Localization.Away u) (e r2).val := by
    have ha1 : α (a1Phi0 k r1) = algebraMap (MvPolynomial (Fin 2) k) (Localization.Away u) (e r1).val := by
      simpa [AlgHom.comp_apply] using AlgHom.congr_fun hcomp (e r1)
    have ha2 : α (a1Phi0 k r2) = algebraMap (MvPolynomial (Fin 2) k) (Localization.Away u) (e r2).val := by
      simpa [AlgHom.comp_apply] using AlgHom.congr_fun hcomp (e r2)
    rw [← ha1, ← ha2, hα]
  have hinj_loc : Function.Injective (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away u)) :=
    IsLocalization.injective (M := Submonoid.powers u) (Localization.Away u) (by
      intro s hs; obtain ⟨n, rfl⟩ := hs
      exact pow_mem (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero 0)) n)
  exact e.injective (Subtype.ext (hinj_loc heq_loc))

private lemma a1_inj_phi1 (k : Type) [Field k] (hinj_φ0 : Function.Injective (a1Phi0 k)) :
    Function.Injective (a1Phi1 k) := by
  have hrel_a1 : a1Gen k 0 * a1Gen k 1 = a1Gen k 2 ^ 2 := a1_rel k
  let swapFree : MvPolynomial (Fin 3) k →ₐ[k] A1Ring k :=
    MvPolynomial.aeval fun i : Fin 3 => match i with | 0 => a1Gen k 1 | 1 => a1Gen k 0 | 2 => a1Gen k 2
  let swap : A1Ring k →ₐ[k] A1Ring k := Ideal.Quotient.liftₐ (a1Ideal k) swapFree
    (by intro p hp; obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
        simp [swapFree, mul_comm, hrel_a1])
  have hs0 : swap (a1Gen k 0) = a1Gen k 1 := by change swapFree (MvPolynomial.X 0) = _; exact MvPolynomial.aeval_X _ 0
  have hs1 : swap (a1Gen k 1) = a1Gen k 0 := by change swapFree (MvPolynomial.X 1) = _; exact MvPolynomial.aeval_X _ 1
  have hs2 : swap (a1Gen k 2) = a1Gen k 2 := by change swapFree (MvPolynomial.X 2) = _; exact MvPolynomial.aeval_X _ 2
  have hswap_inj : Function.Injective swap := by
    have hss : swap.comp swap = AlgHom.id k _ := by
      apply Ideal.Quotient.algHom_ext; apply MvPolynomial.algHom_ext; intro i
      fin_cases i
      · change swap (swap (a1Gen k 0)) = a1Gen k 0; rw [hs0, hs1]
      · change swap (swap (a1Gen k 1)) = a1Gen k 1; rw [hs1, hs0]
      · change swap (swap (a1Gen k 2)) = a1Gen k 2; rw [hs2, hs2]
    exact Function.LeftInverse.injective (fun r => AlgHom.congr_fun hss r)
  have hcomp : a1Phi1 k = (a1Phi0 k).comp swap := by
    apply Ideal.Quotient.algHom_ext; apply MvPolynomial.algHom_ext; intro i
    fin_cases i
    · change a1Phi1 k (a1Gen k 0) = a1Phi0 k (swap (a1Gen k 0)); rw [a1Phi1_0, hs0, a1Phi0_1]
    · change a1Phi1 k (a1Gen k 1) = a1Phi0 k (swap (a1Gen k 1)); rw [a1Phi1_1, hs1, a1Phi0_0]
    · change a1Phi1 k (a1Gen k 2) = a1Phi0 k (swap (a1Gen k 2)); rw [a1Phi1_2, hs2, a1Phi0_2]
  rw [hcomp]; exact hinj_φ0.comp hswap_inj

set_option maxHeartbeats 400000 in
private lemma a1_overlap (k : Type) [Field k] :
    ∃ τ : Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ≃ₐ[k]
          Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) k),
      algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)) (MvPolynomial.X 0) = τ (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)) (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2)) ∧
      τ (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)) (MvPolynomial.X 0)) = algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)) (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) ∧
      τ (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)) (MvPolynomial.X 1)) * algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)) (MvPolynomial.X 1) = 1 ∧
      (∀ r : A1Ring k, τ (algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)) (a1Phi0 k r)) = algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (MvPolynomial.X 1 : MvPolynomial (Fin 2) k)) (a1Phi1 k r)) := by
  let u : MvPolynomial (Fin 2) k := MvPolynomial.X 0
  let v : MvPolynomial (Fin 2) k := MvPolynomial.X 1
  let Lv := Localization.Away v
  let τBase : MvPolynomial (Fin 2) k →ₐ[k] Lv := MvPolynomial.aeval fun i : Fin 2 =>
    match i with | 0 => algebraMap (MvPolynomial (Fin 2) k) Lv (u * v ^ 2) | 1 => IsLocalization.Away.invSelf v
  let τ : Lv →ₐ[k] Lv := IsLocalization.liftAlgHom (M := Submonoid.powers v) (f := τBase) (by
    rintro ⟨p, n, rfl⟩
    rw [map_pow, show τBase v = IsLocalization.Away.invSelf v from MvPolynomial.aeval_X _ 1]
    exact (isUnit_iff_exists_inv.mpr ⟨algebraMap (MvPolynomial (Fin 2) k) Lv v,
      by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf v⟩).pow n)
  have hτ_alg : ∀ p : MvPolynomial (Fin 2) k, τ (algebraMap (MvPolynomial (Fin 2) k) Lv p) = τBase p := fun p => by
    change IsLocalization.lift _ (algebraMap (MvPolynomial (Fin 2) k) Lv p) = τBase p
    exact IsLocalization.lift_eq _ p
  have hτ_u_base : τBase u = algebraMap (MvPolynomial (Fin 2) k) Lv (u * v ^ 2) := MvPolynomial.aeval_X _ 0
  have hτ_v_base : τBase v = IsLocalization.Away.invSelf v := MvPolynomial.aeval_X _ 1
  have hτ_inv_v : τ (IsLocalization.Away.invSelf v) = algebraMap (MvPolynomial (Fin 2) k) Lv v := by
    have h1 := congr_arg τ (IsLocalization.Away.mul_invSelf (S := Lv) v)
    rw [map_mul, map_one, hτ_alg, hτ_v_base] at h1
    calc τ (IsLocalization.Away.invSelf v)
        = algebraMap (MvPolynomial (Fin 2) k) Lv v * (IsLocalization.Away.invSelf v * τ (IsLocalization.Away.invSelf v)) := by
            rw [← mul_assoc, IsLocalization.Away.mul_invSelf v, one_mul]
      _ = algebraMap (MvPolynomial (Fin 2) k) Lv v := by rw [h1, mul_one]
  have hτ_sq : τ.comp τ = AlgHom.id k Lv := by
    apply IsLocalization.algHom_ext (Submonoid.powers v)
    apply MvPolynomial.algHom_ext; intro i; fin_cases i
    · change τ (τ (algebraMap (MvPolynomial (Fin 2) k) Lv u)) = algebraMap (MvPolynomial (Fin 2) k) Lv u
      rw [hτ_alg, hτ_u_base, map_mul, map_pow, map_mul τ, map_pow τ, hτ_alg, hτ_alg, hτ_u_base, hτ_v_base,
        map_mul, map_pow, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf v, one_pow, mul_one]
    · change τ (τ (algebraMap (MvPolynomial (Fin 2) k) Lv v)) = algebraMap (MvPolynomial (Fin 2) k) Lv v
      rw [hτ_alg, hτ_v_base]; exact hτ_inv_v
  let τEquiv : Lv ≃ₐ[k] Lv := AlgEquiv.ofAlgHom τ τ hτ_sq hτ_sq
  have hτ_u : τEquiv (algebraMap (MvPolynomial (Fin 2) k) Lv u) = algebraMap (MvPolynomial (Fin 2) k) Lv (u * v ^ 2) :=
    (hτ_alg u).trans hτ_u_base
  have hτ_uv2 : algebraMap (MvPolynomial (Fin 2) k) Lv u = τEquiv (algebraMap (MvPolynomial (Fin 2) k) Lv (u * v ^ 2)) := by
    rw [← hτ_u]; exact (AlgHom.congr_fun hτ_sq (algebraMap (MvPolynomial (Fin 2) k) Lv u)).symm
  have hτ_v : τEquiv (algebraMap (MvPolynomial (Fin 2) k) Lv v) * algebraMap (MvPolynomial (Fin 2) k) Lv v = 1 := by
    change τ (algebraMap (MvPolynomial (Fin 2) k) Lv v) * algebraMap (MvPolynomial (Fin 2) k) Lv v = 1
    rw [hτ_alg, hτ_v_base, mul_comm]; exact IsLocalization.Away.mul_invSelf v
  have hτ_compat : ∀ r : A1Ring k, τEquiv (algebraMap (MvPolynomial (Fin 2) k) Lv (a1Phi0 k r)) = algebraMap (MvPolynomial (Fin 2) k) Lv (a1Phi1 k r) := by
    have hcomp : τ.comp ((IsScalarTower.toAlgHom k (MvPolynomial (Fin 2) k) Lv).comp (a1Phi0 k)) = (IsScalarTower.toAlgHom k (MvPolynomial (Fin 2) k) Lv).comp (a1Phi1 k) := by
      apply Ideal.Quotient.algHom_ext; apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · change τ (algebraMap (MvPolynomial (Fin 2) k) Lv (a1Phi0 k (a1Gen k 0))) = algebraMap (MvPolynomial (Fin 2) k) Lv (a1Phi1 k (a1Gen k 0))
        rw [a1Phi0_0, a1Phi1_0]; exact hτ_u
      · change τ (algebraMap (MvPolynomial (Fin 2) k) Lv (a1Phi0 k (a1Gen k 1))) = algebraMap (MvPolynomial (Fin 2) k) Lv (a1Phi1 k (a1Gen k 1))
        rw [a1Phi0_1, a1Phi1_1]; exact hτ_uv2.symm
      · change τ (algebraMap (MvPolynomial (Fin 2) k) Lv (a1Phi0 k (a1Gen k 2))) = algebraMap (MvPolynomial (Fin 2) k) Lv (a1Phi1 k (a1Gen k 2))
        rw [a1Phi0_2, a1Phi1_2, map_mul, map_mul, hτ_alg, hτ_alg, hτ_u_base, hτ_v_base,
          map_mul, map_pow, sq]
        calc algebraMap (MvPolynomial (Fin 2) k) Lv u *
              (algebraMap (MvPolynomial (Fin 2) k) Lv v * algebraMap (MvPolynomial (Fin 2) k) Lv v) *
              IsLocalization.Away.invSelf v
            = (algebraMap (MvPolynomial (Fin 2) k) Lv u * algebraMap (MvPolynomial (Fin 2) k) Lv v) *
              (algebraMap (MvPolynomial (Fin 2) k) Lv v * IsLocalization.Away.invSelf v) := by ring
          _ = algebraMap (MvPolynomial (Fin 2) k) Lv (MvPolynomial.X 0) *
              algebraMap (MvPolynomial (Fin 2) k) Lv (MvPolynomial.X 1) := by
                rw [IsLocalization.Away.mul_invSelf v, mul_one]
    intro r; exact AlgHom.congr_fun hcomp r
  exact ⟨τEquiv, hτ_uv2, hτ_u, hτ_v, hτ_compat⟩

private lemma a1_psi0 (k : Type) [Field k] :
    ∃ ψ0 : Localization.Away (a1Gen k 0) ≃ₐ[k] Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) k),
      ∀ r : A1Ring k, ψ0 (algebraMap (A1Ring k) (Localization.Away (a1Gen k 0)) r) =
        algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)) (a1Phi0 k r) := by
  let u : MvPolynomial (Fin 2) k := MvPolynomial.X 0
  let Lu := Localization.Away u
  have hrel_a1 : a1Gen k 0 * a1Gen k 1 = a1Gen k 2 ^ 2 := a1_rel k
  let ψ0 : Localization.Away (a1Gen k 0) →ₐ[k] Lu :=
    IsLocalization.liftAlgHom (M := Submonoid.powers (a1Gen k 0))
      (f := (IsScalarTower.toAlgHom k (MvPolynomial (Fin 2) k) Lu).comp (a1Phi0 k)) (by
        rintro ⟨p, n, rfl⟩
        rw [map_pow]; change IsUnit (algebraMap (MvPolynomial (Fin 2) k) Lu (a1Phi0 k (a1Gen k 0)) ^ n)
        rw [a1Phi0_0]; exact (IsLocalization.Away.algebraMap_isUnit u).pow n)
  let χ0Base : MvPolynomial (Fin 2) k →ₐ[k] Localization.Away (a1Gen k 0) := MvPolynomial.aeval fun i : Fin 2 =>
    match i with
    | 0 => algebraMap (A1Ring k) _ (a1Gen k 0)
    | 1 => algebraMap (A1Ring k) _ (a1Gen k 2) * IsLocalization.Away.invSelf (S := Localization.Away (a1Gen k 0)) (a1Gen k 0)
  let χ0 : Lu →ₐ[k] Localization.Away (a1Gen k 0) :=
    IsLocalization.liftAlgHom (M := Submonoid.powers u) (f := χ0Base) (by
      rintro ⟨p, n, rfl⟩
      rw [map_pow, show χ0Base u = algebraMap (A1Ring k) (Localization.Away (a1Gen k 0)) (a1Gen k 0) from MvPolynomial.aeval_X _ 0]
      exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (a1Gen k 0)) (a1Gen k 0)).pow n)
  have hψ0_alg : ∀ r : A1Ring k, ψ0 (algebraMap (A1Ring k) (Localization.Away (a1Gen k 0)) r) = algebraMap (MvPolynomial (Fin 2) k) Lu (a1Phi0 k r) := fun r => by
    change IsLocalization.lift _ (algebraMap (A1Ring k) (Localization.Away (a1Gen k 0)) r) = _
    exact IsLocalization.lift_eq _ r
  have hχ0_alg : ∀ p : MvPolynomial (Fin 2) k, χ0 (algebraMap (MvPolynomial (Fin 2) k) Lu p) = χ0Base p := fun p => by
    change IsLocalization.lift _ (algebraMap (MvPolynomial (Fin 2) k) Lu p) = _
    exact IsLocalization.lift_eq _ p
  have hχ0_u : χ0Base u = algebraMap (A1Ring k) (Localization.Away (a1Gen k 0)) (a1Gen k 0) := MvPolynomial.aeval_X _ 0
  have hχ0_v : χ0Base (MvPolynomial.X 1) = algebraMap (A1Ring k) (Localization.Away (a1Gen k 0)) (a1Gen k 2) * IsLocalization.Away.invSelf (a1Gen k 0) := MvPolynomial.aeval_X _ 1
  have hψ0_χ0 : ψ0.comp χ0 = AlgHom.id k Lu := by
    apply IsLocalization.algHom_ext (Submonoid.powers u)
    apply MvPolynomial.algHom_ext; intro i; fin_cases i
    · change ψ0 (χ0 (algebraMap (MvPolynomial (Fin 2) k) Lu u)) = algebraMap (MvPolynomial (Fin 2) k) Lu u
      rw [hχ0_alg, hχ0_u, hψ0_alg, a1Phi0_0]
    · change ψ0 (χ0 (algebraMap (MvPolynomial (Fin 2) k) Lu (MvPolynomial.X 1))) = algebraMap (MvPolynomial (Fin 2) k) Lu (MvPolynomial.X 1)
      rw [hχ0_alg, hχ0_v, map_mul, hψ0_alg, a1Phi0_2, map_mul]
      have hinv : algebraMap (MvPolynomial (Fin 2) k) Lu u * ψ0 (IsLocalization.Away.invSelf (a1Gen k 0)) = 1 := by
        have := congr_arg ψ0 (IsLocalization.Away.mul_invSelf (S := Localization.Away (a1Gen k 0)) (a1Gen k 0))
        rw [map_mul, map_one, hψ0_alg, a1Phi0_0] at this
        exact this
      rw [mul_comm (algebraMap (MvPolynomial (Fin 2) k) Lu u), mul_assoc, hinv, mul_one]
  have hχ0_ψ0 : χ0.comp ψ0 = AlgHom.id k (Localization.Away (a1Gen k 0)) := by
    apply IsLocalization.algHom_ext (Submonoid.powers (a1Gen k 0))
    apply Ideal.Quotient.algHom_ext; apply MvPolynomial.algHom_ext; intro i
    have hx_inv : algebraMap (A1Ring k) (Localization.Away (a1Gen k 0)) (a1Gen k 0) *
        IsLocalization.Away.invSelf (a1Gen k 0) = 1 := IsLocalization.Away.mul_invSelf _
    fin_cases i
    · change χ0 (ψ0 (algebraMap _ _ (a1Gen k 0))) = algebraMap _ _ (a1Gen k 0)
      rw [hψ0_alg, a1Phi0_0, hχ0_alg]; exact MvPolynomial.aeval_X _ 0
    · change χ0 (ψ0 (algebraMap _ _ (a1Gen k 1))) = algebraMap _ _ (a1Gen k 1)
      rw [hψ0_alg, a1Phi0_1, hχ0_alg]
      simp only [χ0Base, map_mul, map_pow, MvPolynomial.aeval_X, mul_pow]
      rw [← mul_assoc, mul_comm _ (algebraMap _ _ (a1Gen k 2) ^ 2),
        show algebraMap (A1Ring k) (Localization.Away (a1Gen k 0)) (a1Gen k 2) ^ 2 *
            algebraMap (A1Ring k) _ (a1Gen k 0) * IsLocalization.Away.invSelf (a1Gen k 0) ^ 2 =
            algebraMap (A1Ring k) _ (a1Gen k 0 * a1Gen k 1) *
            (algebraMap (A1Ring k) _ (a1Gen k 0) * IsLocalization.Away.invSelf (a1Gen k 0) ^ 2) by
          rw [← map_pow, ← hrel_a1]; ring,
        map_mul, show algebraMap (A1Ring k) (Localization.Away (a1Gen k 0)) (a1Gen k 0) *
            algebraMap (A1Ring k) _ (a1Gen k 1) *
            (algebraMap (A1Ring k) _ (a1Gen k 0) * IsLocalization.Away.invSelf (a1Gen k 0) ^ 2) =
            (algebraMap (A1Ring k) _ (a1Gen k 0) * IsLocalization.Away.invSelf (a1Gen k 0)) ^ 2 *
            algebraMap (A1Ring k) _ (a1Gen k 1) by ring,
        hx_inv, one_pow, one_mul]
    · change χ0 (ψ0 (algebraMap _ _ (a1Gen k 2))) = algebraMap _ _ (a1Gen k 2)
      rw [hψ0_alg, a1Phi0_2, hχ0_alg]
      simp only [χ0Base, map_mul, MvPolynomial.aeval_X]
      rw [mul_comm (algebraMap _ _ (a1Gen k 2)), ← mul_assoc, hx_inv, one_mul]
  exact ⟨AlgEquiv.ofAlgHom ψ0 χ0 hψ0_χ0 hχ0_ψ0, hψ0_alg⟩

private lemma a1_psi1 (k : Type) [Field k] :
    ∃ ψ1 : Localization.Away (a1Gen k 1) ≃ₐ[k] Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) k),
      ∀ r : A1Ring k, ψ1 (algebraMap (A1Ring k) (Localization.Away (a1Gen k 1)) r) =
        algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)) (a1Phi1 k r) := by
  let u : MvPolynomial (Fin 2) k := MvPolynomial.X 0
  let Lu := Localization.Away u
  have hrel_a1 : a1Gen k 0 * a1Gen k 1 = a1Gen k 2 ^ 2 := a1_rel k
  let ψ1 : Localization.Away (a1Gen k 1) →ₐ[k] Lu :=
    IsLocalization.liftAlgHom (M := Submonoid.powers (a1Gen k 1))
      (f := (IsScalarTower.toAlgHom k (MvPolynomial (Fin 2) k) Lu).comp (a1Phi1 k)) (by
        rintro ⟨p, n, rfl⟩
        rw [map_pow]; change IsUnit (algebraMap (MvPolynomial (Fin 2) k) Lu (a1Phi1 k (a1Gen k 1)) ^ n)
        rw [a1Phi1_1]; exact (IsLocalization.Away.algebraMap_isUnit u).pow n)
  let χ1Base : MvPolynomial (Fin 2) k →ₐ[k] Localization.Away (a1Gen k 1) := MvPolynomial.aeval fun i : Fin 2 =>
    match i with
    | 0 => algebraMap (A1Ring k) _ (a1Gen k 1)
    | 1 => algebraMap (A1Ring k) _ (a1Gen k 2) * IsLocalization.Away.invSelf (S := Localization.Away (a1Gen k 1)) (a1Gen k 1)
  let χ1 : Lu →ₐ[k] Localization.Away (a1Gen k 1) :=
    IsLocalization.liftAlgHom (M := Submonoid.powers u) (f := χ1Base) (by
      rintro ⟨p, n, rfl⟩
      rw [map_pow, show χ1Base u = algebraMap (A1Ring k) (Localization.Away (a1Gen k 1)) (a1Gen k 1) from MvPolynomial.aeval_X _ 0]
      exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (a1Gen k 1)) (a1Gen k 1)).pow n)
  have hψ1_alg : ∀ r : A1Ring k, ψ1 (algebraMap (A1Ring k) (Localization.Away (a1Gen k 1)) r) = algebraMap (MvPolynomial (Fin 2) k) Lu (a1Phi1 k r) := fun r => by
    change IsLocalization.lift _ (algebraMap (A1Ring k) (Localization.Away (a1Gen k 1)) r) = _
    exact IsLocalization.lift_eq _ r
  have hχ1_alg : ∀ p : MvPolynomial (Fin 2) k, χ1 (algebraMap (MvPolynomial (Fin 2) k) Lu p) = χ1Base p := fun p => by
    change IsLocalization.lift _ (algebraMap (MvPolynomial (Fin 2) k) Lu p) = _
    exact IsLocalization.lift_eq _ p
  have hχ1_u : χ1Base u = algebraMap (A1Ring k) (Localization.Away (a1Gen k 1)) (a1Gen k 1) := MvPolynomial.aeval_X _ 0
  have hχ1_v : χ1Base (MvPolynomial.X 1) = algebraMap (A1Ring k) (Localization.Away (a1Gen k 1)) (a1Gen k 2) * IsLocalization.Away.invSelf (a1Gen k 1) := MvPolynomial.aeval_X _ 1
  have hψ1_χ1 : ψ1.comp χ1 = AlgHom.id k Lu := by
    apply IsLocalization.algHom_ext (Submonoid.powers u)
    apply MvPolynomial.algHom_ext; intro i; fin_cases i
    · change ψ1 (χ1 (algebraMap (MvPolynomial (Fin 2) k) Lu u)) = algebraMap (MvPolynomial (Fin 2) k) Lu u
      rw [hχ1_alg, hχ1_u, hψ1_alg, a1Phi1_1]
    · change ψ1 (χ1 (algebraMap (MvPolynomial (Fin 2) k) Lu (MvPolynomial.X 1))) = algebraMap (MvPolynomial (Fin 2) k) Lu (MvPolynomial.X 1)
      rw [hχ1_alg, hχ1_v, map_mul, hψ1_alg, a1Phi1_2, map_mul]
      have hinv : algebraMap (MvPolynomial (Fin 2) k) Lu u * ψ1 (IsLocalization.Away.invSelf (a1Gen k 1)) = 1 := by
        have := congr_arg ψ1 (IsLocalization.Away.mul_invSelf (S := Localization.Away (a1Gen k 1)) (a1Gen k 1))
        rw [map_mul, map_one, hψ1_alg, a1Phi1_1] at this
        exact this
      rw [mul_comm (algebraMap (MvPolynomial (Fin 2) k) Lu u), mul_assoc, hinv, mul_one]
  have hχ1_ψ1 : χ1.comp ψ1 = AlgHom.id k (Localization.Away (a1Gen k 1)) := by
    apply IsLocalization.algHom_ext (Submonoid.powers (a1Gen k 1))
    apply Ideal.Quotient.algHom_ext; apply MvPolynomial.algHom_ext; intro i
    have hy_inv : algebraMap (A1Ring k) (Localization.Away (a1Gen k 1)) (a1Gen k 1) *
        IsLocalization.Away.invSelf (a1Gen k 1) = 1 := IsLocalization.Away.mul_invSelf _
    fin_cases i
    · change χ1 (ψ1 (algebraMap _ _ (a1Gen k 0))) = algebraMap _ _ (a1Gen k 0)
      rw [hψ1_alg, a1Phi1_0, hχ1_alg]
      simp only [χ1Base, map_mul, map_pow, MvPolynomial.aeval_X, mul_pow]
      rw [show algebraMap (A1Ring k) (Localization.Away (a1Gen k 1)) (a1Gen k 1) *
            (algebraMap (A1Ring k) _ (a1Gen k 2) ^ 2 * IsLocalization.Away.invSelf (a1Gen k 1) ^ 2) =
            algebraMap (A1Ring k) _ (a1Gen k 0 * a1Gen k 1) *
            (algebraMap (A1Ring k) _ (a1Gen k 1) * IsLocalization.Away.invSelf (a1Gen k 1) ^ 2) by
          rw [← map_pow, ← hrel_a1]; ring,
        map_mul, show algebraMap (A1Ring k) (Localization.Away (a1Gen k 1)) (a1Gen k 0) *
            algebraMap (A1Ring k) _ (a1Gen k 1) *
            (algebraMap (A1Ring k) _ (a1Gen k 1) * IsLocalization.Away.invSelf (a1Gen k 1) ^ 2) =
            (algebraMap (A1Ring k) _ (a1Gen k 1) * IsLocalization.Away.invSelf (a1Gen k 1)) ^ 2 *
            algebraMap (A1Ring k) _ (a1Gen k 0) by ring,
        hy_inv, one_pow, one_mul]
    · change χ1 (ψ1 (algebraMap _ _ (a1Gen k 1))) = algebraMap _ _ (a1Gen k 1)
      rw [hψ1_alg, a1Phi1_1, hχ1_alg]; exact MvPolynomial.aeval_X _ 0
    · change χ1 (ψ1 (algebraMap _ _ (a1Gen k 2))) = algebraMap _ _ (a1Gen k 2)
      rw [hψ1_alg, a1Phi1_2, hχ1_alg]
      simp only [χ1Base, map_mul, MvPolynomial.aeval_X]
      rw [mul_comm (algebraMap _ _ (a1Gen k 2)), ← mul_assoc, hy_inv, one_mul]
  exact ⟨AlgEquiv.ofAlgHom ψ1 χ1 hψ1_χ1 hχ1_ψ1, hψ1_alg⟩

private lemma a1_exc (k : Type) [Field k] :
    Nonempty ((MvPolynomial (Fin 2) k ⧸ (Ideal.span { MvPolynomial.X 0 } : Ideal (MvPolynomial (Fin 2) k))) ≃ₐ[k] Polynomial k) := by
  let u : MvPolynomial (Fin 2) k := MvPolynomial.X 0
  let v : MvPolynomial (Fin 2) k := MvPolynomial.X 1
  let qHom : MvPolynomial (Fin 2) k ⧸ Ideal.span {u} →ₐ[k] Polynomial k :=
    Ideal.Quotient.liftₐ (Ideal.span {u}) (MvPolynomial.aeval fun i : Fin 2 =>
      match i with | 0 => 0 | 1 => Polynomial.X) (by
      intro p hp; obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp; simp [u])
  let qInv : Polynomial k →ₐ[k] MvPolynomial (Fin 2) k ⧸ Ideal.span {u} :=
    Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {u}) v)
  have hq1 : qHom.comp qInv = AlgHom.id k (Polynomial k) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, Polynomial.aeval_X]
    exact MvPolynomial.aeval_X _ 1
  have hq2 : qInv.comp qHom = AlgHom.id k (MvPolynomial (Fin 2) k ⧸ Ideal.span {u}) := by
    apply Ideal.Quotient.algHom_ext; apply MvPolynomial.algHom_ext; intro i; fin_cases i
    · change qInv (qHom (Ideal.Quotient.mk _ u)) = Ideal.Quotient.mk _ u
      change qInv ((MvPolynomial.aeval fun i : Fin 2 => match i with | 0 => 0 | 1 => Polynomial.X) (MvPolynomial.X 0)) = Ideal.Quotient.mk _ u
      rw [MvPolynomial.aeval_X, map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))).symm
    · change qInv (qHom (Ideal.Quotient.mk _ v)) = Ideal.Quotient.mk _ v
      change qInv ((MvPolynomial.aeval fun i : Fin 2 => match i with | 0 => 0 | 1 => Polynomial.X) (MvPolynomial.X 1)) = Ideal.Quotient.mk _ v
      rw [MvPolynomial.aeval_X]; exact Polynomial.aeval_X _
  exact ⟨AlgEquiv.ofAlgHom qHom qInv hq1 hq2⟩

end OMAMo336939Proof

theorem OMA.solution : type_of% @OMA.S_mo_336939.main := by
  intro k _ h2
  obtain ⟨e, he0, he1, he2, hev⟩ := OMAMo336939Proof.a1_iso_even k h2
  obtain ⟨hdom, hufd⟩ := OMAMo336939Proof.a1_not_ufd k e he0 he1 he2 hev
  have hinj0 := OMAMo336939Proof.a1_inj_phi0 k e he0 he1 he2
  have hinj1 := OMAMo336939Proof.a1_inj_phi1 k hinj0
  obtain ⟨τ, hτ1, hτ2, hτ3, hτ4⟩ := OMAMo336939Proof.a1_overlap k
  exact ⟨⟨e, he0, he1, he2, hev⟩, hdom, hufd,
    OMAMo336939Proof.a1Phi0 k, OMAMo336939Proof.a1Phi1 k, τ,
    OMAMo336939Proof.a1Phi0_0 k, OMAMo336939Proof.a1Phi0_1 k, OMAMo336939Proof.a1Phi0_2 k,
    OMAMo336939Proof.a1Phi1_0 k, OMAMo336939Proof.a1Phi1_1 k, OMAMo336939Proof.a1Phi1_2 k,
    hinj0, hinj1, hτ1, hτ2, hτ3, hτ4,
    OMAMo336939Proof.a1_psi0 k, OMAMo336939Proof.a1_psi1 k, OMAMo336939Proof.a1_exc k⟩

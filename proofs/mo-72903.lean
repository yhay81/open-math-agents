import OMAStatements.S_mo_72903
import Mathlib

open OMA.S_mo_72903
open scoped TensorProduct

namespace OMA.P_mo_72903

private lemma signInv_monomial {R : Type*} [CommRing R] (d : Fin 2 →₀ ℕ) (c : R) :
    signInv R (MvPolynomial.monomial d c) =
      ((-1 : R) ^ (d 0 + d 1)) • MvPolynomial.monomial d c := by
  unfold signInv
  have hneg : ∀ i : Fin 2,
      (-(MvPolynomial.X i : MvPolynomial (Fin 2) R)) = MvPolynomial.C (-1) * MvPolynomial.X i :=
    fun i => by rw [map_neg, map_one, neg_one_mul]
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype d (fun i k => (-(MvPolynomial.X i : MvPolynomial (Fin 2) R)) ^ k) (fun _ => by simp)]
  rw [Fin.prod_univ_two]
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype d (fun i k => (MvPolynomial.X i : MvPolynomial (Fin 2) R) ^ k) (fun _ => by simp)]
  rw [Fin.prod_univ_two]
  rw [hneg 0, hneg 1, mul_pow, mul_pow, ← map_pow, ← map_pow, pow_add,
      Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]
  ring

private lemma coeff_signInv {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R)
    (d : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff d (signInv R f) = (-1 : R) ^ (d 0 + d 1) * MvPolynomial.coeff d f := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add (signInv R), MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq, mul_add]
  | monomial e c =>
    rw [signInv_monomial, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial]
    by_cases h : e = d
    · subst h; simp
    · simp [h]

private lemma mem_invAlg_iff {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R) :
    f ∈ invAlg R ↔ ∀ d : Fin 2 →₀ ℕ, Odd (d 0 + d 1) → (2 : R) * MvPolynomial.coeff d f = 0 := by
  change signInv R f = f ↔ _
  rw [MvPolynomial.ext_iff]
  constructor
  · intro h d hd
    have hc := h d
    rw [coeff_signInv, hd.neg_one_pow] at hc
    linear_combination -hc
  · intro h d
    rw [coeff_signInv]
    rcases Nat.even_or_odd (d 0 + d 1) with he | ho
    · rw [he.neg_one_pow, one_mul]
    · rw [ho.neg_one_pow]
      have h2 := h d ho
      linear_combination -h2

private lemma even_monomial_mem_invAlg (R : Type*) [CommRing R] (d : Fin 2 →₀ ℕ)
    (hd : Even (d 0 + d 1)) : MvPolynomial.monomial d (1 : R) ∈ invAlg R := by
  rw [mem_invAlg_iff]
  intro e he
  have hne : d ≠ e := fun heq => (Nat.not_even_iff_odd.mpr (heq ▸ he)) hd
  simp [MvPolynomial.coeff_monomial, hne]

private noncomputable def mkInv2 (f : MvPolynomial (Fin 2) (ZMod 2)) : invAlg (ZMod 2) :=
  ⟨f, (mem_invAlg_iff f).mpr (fun _ _ => by simp [show (2 : ZMod 2) = 0 by decide])⟩

private lemma bc_tmul_val {p : ℕ} (c : ZMod p) (f : invAlg ℤ) :
    (baseChangeAlg p (c ⊗ₜ[ℤ] f)).1 = c • MvPolynomial.map (Int.castRingHom (ZMod p)) f.1 := by
  have h : baseChangeAlg p (c ⊗ₜ[ℤ] f) =
      Algebra.ofId (ZMod p) (invAlg (ZMod p)) c * redInv p f :=
    Algebra.TensorProduct.lift_tmul
      (Algebra.ofId (ZMod p) (invAlg (ZMod p)))
      { toRingHom := redInv p
        commutes' := fun r => Subtype.ext (by simp [redInv]) }
      (fun _ _ => mul_comm _ _) c f
  rw [show (baseChangeAlg p (c ⊗ₜ[ℤ] f)).1 = (invAlg (ZMod p)).val (baseChangeAlg p (c ⊗ₜ[ℤ] f)) from rfl, h]
  change algebraMap (ZMod p) (MvPolynomial (Fin 2) (ZMod p)) c *
      MvPolynomial.map (Int.castRingHom (ZMod p)) f.1 = _
  rw [Algebra.smul_def]

private lemma coeff_bc_tmul {p : ℕ} (c : ZMod p) (f : invAlg ℤ) (d : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff d ((baseChangeAlg p (c ⊗ₜ[ℤ] f)).1) =
      c * ((MvPolynomial.coeff d f.1 : ℤ) : ZMod p) := by
  rw [bc_tmul_val, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_map]; rfl

private lemma coeff_map_eq_zero_of_odd {p : ℕ} (t : (ZMod p) ⊗[ℤ] invAlg ℤ)
    (d : Fin 2 →₀ ℕ) (hd : Odd (d 0 + d 1)) :
    MvPolynomial.coeff d ((baseChangeAlg p t).1) = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul c f =>
    rw [coeff_bc_tmul]
    have hf0 : MvPolynomial.coeff d f.1 = 0 := by
      have h2 := (mem_invAlg_iff f.1).mp f.2 d hd
      omega
    rw [hf0, Int.cast_zero, mul_zero]
  | add x y hx hy =>
    rw [map_add]
    change MvPolynomial.coeff d ((baseChangeAlg p x).1 + (baseChangeAlg p y).1) = 0
    rw [MvPolynomial.coeff_add, hx, hy, add_zero]

private noncomputable def evenMonoInt (d : Fin 2 →₀ ℕ) : invAlg ℤ :=
  open scoped Classical in
  if hd : Even (d 0 + d 1) then ⟨MvPolynomial.monomial d 1, even_monomial_mem_invAlg ℤ d hd⟩ else 0

private lemma coeff_zero_of_not_mem {R : Type*} [CommRing R] {f : MvPolynomial (Fin 2) R}
    {d : Fin 2 →₀ ℕ} (hd : d ∉ f.support) : MvPolynomial.coeff d f = 0 := by
  by_contra hne
  exact hd (MvPolynomial.mem_support_iff.mpr hne)

private noncomputable def invLin (p : ℕ) : invAlg (ZMod p) →ₗ[ZMod p] (ZMod p) ⊗[ℤ] invAlg ℤ where
  toFun g := ∑ d ∈ g.1.support, MvPolynomial.coeff d g.1 ⊗ₜ[ℤ] evenMonoInt d
  map_add' g₁ g₂ := by
    have hsub1 : g₁.1.support ⊆ g₁.1.support ∪ g₂.1.support := Finset.subset_union_left
    have hsub2 : g₂.1.support ⊆ g₁.1.support ∪ g₂.1.support := Finset.subset_union_right
    have hsub12 : (g₁.1 + g₂.1).support ⊆ g₁.1.support ∪ g₂.1.support := MvPolynomial.support_add
    change ∑ d ∈ (g₁.1 + g₂.1).support, MvPolynomial.coeff d (g₁.1 + g₂.1) ⊗ₜ[ℤ] evenMonoInt d =
      ∑ d ∈ g₁.1.support, MvPolynomial.coeff d g₁.1 ⊗ₜ[ℤ] evenMonoInt d +
      ∑ d ∈ g₂.1.support, MvPolynomial.coeff d g₂.1 ⊗ₜ[ℤ] evenMonoInt d
    rw [Finset.sum_subset hsub12 (fun d _ hd => by rw [coeff_zero_of_not_mem hd, TensorProduct.zero_tmul]),
        Finset.sum_subset hsub1 (fun d _ hd => by rw [coeff_zero_of_not_mem hd, TensorProduct.zero_tmul]),
        Finset.sum_subset hsub2 (fun d _ hd => by rw [coeff_zero_of_not_mem hd, TensorProduct.zero_tmul]),
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [MvPolynomial.coeff_add, TensorProduct.add_tmul]
  map_smul' c g := by
    change ∑ d ∈ (c • g.1).support, MvPolynomial.coeff d (c • g.1) ⊗ₜ[ℤ] evenMonoInt d =
      c • ∑ d ∈ g.1.support, MvPolynomial.coeff d g.1 ⊗ₜ[ℤ] evenMonoInt d
    have hsub : (c • g.1).support ⊆ g.1.support := MvPolynomial.support_smul
    rw [Finset.sum_subset hsub (fun d _ hd => by rw [coeff_zero_of_not_mem hd, TensorProduct.zero_tmul]),
        Finset.smul_sum]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [MvPolynomial.coeff_smul, smul_eq_mul, TensorProduct.smul_tmul', smul_eq_mul]

private lemma invLin_comp_baseChange (p : ℕ) (t : (ZMod p) ⊗[ℤ] invAlg ℤ) :
    invLin p (baseChangeAlg p t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul c f =>
    have hf_expand : f = ∑ d ∈ f.1.support, (MvPolynomial.coeff d f.1) • evenMonoInt d := by
      apply Subtype.ext
      change f.1 = (invAlg ℤ).val (∑ d ∈ f.1.support, (MvPolynomial.coeff d f.1) • evenMonoInt d)
      rw [map_sum]
      conv_lhs => rw [f.1.as_sum]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      have heven : Even (d 0 + d 1) := by
        by_contra hodd
        rw [Nat.not_even_iff_odd] at hodd
        have h2 := (mem_invAlg_iff f.1).mp f.2 d hodd
        have h0 : MvPolynomial.coeff d f.1 = 0 := by omega
        exact MvPolynomial.mem_support_iff.mp hd h0
      change MvPolynomial.monomial d (MvPolynomial.coeff d f.1) =
        (MvPolynomial.coeff d f.1) • (evenMonoInt d).1
      simp only [evenMonoInt, dif_pos heven, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have hlhs : invLin p (baseChangeAlg p (c ⊗ₜ[ℤ] f)) =
        ∑ d ∈ f.1.support, (c * ((MvPolynomial.coeff d f.1 : ℤ) : ZMod p)) ⊗ₜ[ℤ] evenMonoInt d := by
      change ∑ d ∈ (baseChangeAlg p (c ⊗ₜ[ℤ] f)).1.support,
        MvPolynomial.coeff d (baseChangeAlg p (c ⊗ₜ[ℤ] f)).1 ⊗ₜ[ℤ] evenMonoInt d = _
      have hsub : (baseChangeAlg p (c ⊗ₜ[ℤ] f)).1.support ⊆ f.1.support := by
        intro d hd
        have hne := MvPolynomial.mem_support_iff.mp hd
        rw [coeff_bc_tmul] at hne
        exact MvPolynomial.mem_support_iff.mpr (fun h0 => hne (by rw [h0, Int.cast_zero, mul_zero]))
      rw [Finset.sum_subset hsub (fun d _ hd => by rw [coeff_zero_of_not_mem hd, TensorProduct.zero_tmul])]
      refine Finset.sum_congr rfl (fun d _ => by rw [coeff_bc_tmul])
    rw [hlhs]
    conv_rhs => rw [hf_expand, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [TensorProduct.tmul_smul]
    congr 1
    rw [zsmul_eq_mul, mul_comm]

private lemma baseChange_comp_invLin_even (p : ℕ) (g : invAlg (ZMod p))
    (heven : ∀ d : Fin 2 →₀ ℕ, Odd (d 0 + d 1) → MvPolynomial.coeff d g.1 = 0) :
    baseChangeAlg p (invLin p g) = g := by
  apply Subtype.ext
  change (invAlg (ZMod p)).val
    (baseChangeAlg p (∑ d ∈ g.1.support, MvPolynomial.coeff d g.1 ⊗ₜ[ℤ] evenMonoInt d)) = g.1
  rw [map_sum, map_sum]
  conv_rhs => rw [g.1.as_sum]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hd_ev : Even (d 0 + d 1) := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    exact MvPolynomial.mem_support_iff.mp hd (heven d hodd)
  change (baseChangeAlg p (MvPolynomial.coeff d g.1 ⊗ₜ[ℤ] evenMonoInt d)).1 =
    MvPolynomial.monomial d (MvPolynomial.coeff d g.1)
  rw [bc_tmul_val]
  simp only [evenMonoInt, dif_pos hd_ev, MvPolynomial.map_monomial, map_one,
    MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

private lemma char2_sq_add (a b : MvPolynomial (Fin 2) (ZMod 2)) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h2 : (2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
    rw [show (2 : MvPolynomial (Fin 2) (ZMod 2)) = MvPolynomial.C 2 from (map_ofNat MvPolynomial.C 2).symm]
    simp [show (2 : ZMod 2) = 0 by decide]
  calc (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
    _ = a ^ 2 + b ^ 2 := by rw [h2, zero_mul, add_zero]

private lemma char2_sq_even (f : MvPolynomial (Fin 2) (ZMod 2)) :
    ∀ d : Fin 2 →₀ ℕ, Odd (d 0 + d 1) → MvPolynomial.coeff d (f ^ 2) = 0 := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq =>
    intro d hd
    rw [char2_sq_add, MvPolynomial.coeff_add, hp d hd, hq d hd, add_zero]
  | monomial e c =>
    intro d hd
    rw [sq, MvPolynomial.monomial_mul]
    have hne : e + e ≠ d := by
      intro heq
      rw [← heq] at hd
      simp only [Finsupp.add_apply] at hd
      rcases hd with ⟨k, hk⟩
      omega
    simp [MvPolynomial.coeff_monomial, hne]

private lemma baseChange2_invLin_sq (f : MvPolynomial (Fin 2) (ZMod 2)) :
    baseChangeAlg 2 (invLin 2 (mkInv2 (f ^ 2))) = mkInv2 (f ^ 2) :=
  baseChange_comp_invLin_even 2 (mkInv2 (f ^ 2)) (char2_sq_even f)

end OMA.P_mo_72903

open OMA.P_mo_72903

theorem OMA.solution : type_of% @OMA.S_mo_72903.main := by
  have hinv_top : invAlg (ZMod 2) = ⊤ := by
    ext f
    constructor
    · intro _; trivial
    · intro _; rw [mem_invAlg_iff]; intro _ _; simp [show (2 : ZMod 2) = 0 by decide]
  have hbc2_inj : Function.Injective (baseChangeAlg 2) :=
    Function.LeftInverse.injective (invLin_comp_baseChange 2)
  have hsq_mem : ∀ g : invAlg (ZMod 2), g ^ 2 ∈ (baseChangeAlg 2).range := by
    intro g
    refine ⟨invLin 2 (mkInv2 (g.1 ^ 2)), ?_⟩
    exact baseChange2_invLin_sq g.1
  refine ⟨?_, hinv_top, hbc2_inj, ?_, hsq_mem, ?_, ?_⟩
  · -- Odd prime p: bijective
    intro p hp hp2
    have : Fact p.Prime := ⟨hp⟩
    have hne : (2 : ZMod p) ≠ 0 := by
      intro h
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
      exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) hdvd) hp.two_le)
    refine ⟨Function.LeftInverse.injective (invLin_comp_baseChange p), fun g => ?_⟩
    refine ⟨invLin p g, baseChange_comp_invLin_even p g (fun d hd => ?_)⟩
    have h2 := (mem_invAlg_iff g.1).mp g.2 d hd
    have hmul := congrArg (fun x : ZMod p => (2 : ZMod p)⁻¹ * x) h2
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul, mul_zero] at hmul
    exact hmul
  · -- p = 2: not surjective (misses X 0)
    intro hsurj
    obtain ⟨t, ht⟩ := hsurj (mkInv2 (MvPolynomial.X 0))
    have hodd : Odd ((Finsupp.single (0 : Fin 2) 1) 0 + (Finsupp.single (0 : Fin 2) 1) 1) := by simp
    have h0 := coeff_map_eq_zero_of_odd t (Finsupp.single 0 1) hodd
    rw [ht] at h0
    change MvPolynomial.coeff (Finsupp.single 0 1) (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2)) = 0 at h0
    rw [MvPolynomial.coeff_X, if_pos rfl] at h0
    exact one_ne_zero h0
  · -- Homeomorphism on PrimeSpectrum via g^2 ∈ range (pure char-2 construction!)
    let φ := (baseChangeAlg 2).toRingHom
    have hsurj_comap : Function.Surjective (PrimeSpectrum.comap φ) := by
      intro P
      have hsq_add : ∀ g₁ g₂ : invAlg (ZMod 2), (g₁ + g₂) ^ 2 = g₁ ^ 2 + g₂ ^ 2 :=
        fun g₁ g₂ => Subtype.ext (char2_sq_add g₁.1 g₂.1)
      let Qideal : Ideal (invAlg (ZMod 2)) :=
        { carrier := { g | ∃ a ∈ P.asIdeal, φ a = g ^ 2 }
          zero_mem' := ⟨0, P.asIdeal.zero_mem, by simp⟩
          add_mem' := by
            rintro g₁ g₂ ⟨a₁, ha₁, h1⟩ ⟨a₂, ha₂, h2⟩
            exact ⟨a₁ + a₂, P.asIdeal.add_mem ha₁ ha₂, by rw [map_add, h1, h2, hsq_add]⟩
          smul_mem' := by
            rintro h g ⟨a, ha, hg⟩
            obtain ⟨c, hc⟩ := hsq_mem h
            exact ⟨c * a, P.asIdeal.mul_mem_left c ha, by
              change φ (c * a) = (h * g) ^ 2
              rw [map_mul, hc, hg, mul_pow]⟩ }
      have hQprime : Qideal.IsPrime := by
        refine ⟨?_, ?_⟩
        · intro htop
          have h1 : (1 : invAlg (ZMod 2)) ∈ Qideal := by rw [htop]; trivial
          rcases h1 with ⟨a, ha, h1a⟩
          have : a = 1 := hbc2_inj (by change φ a = φ 1; rw [h1a, one_pow, map_one])
          exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem P.asIdeal (this ▸ ha) isUnit_one)
        · rintro g₁ g₂ ⟨a, ha, h12⟩
          obtain ⟨a₁, h1⟩ := hsq_mem g₁
          obtain ⟨a₂, h2⟩ := hsq_mem g₂
          have ha_eq : a₁ * a₂ = a := hbc2_inj (by
            change φ (a₁ * a₂) = φ a
            rw [map_mul, h1, h2, h12, mul_pow])
          rcases P.isPrime.mem_or_mem (ha_eq ▸ ha) with h | h
          · exact Or.inl ⟨a₁, h, h1⟩
          · exact Or.inr ⟨a₂, h, h2⟩
      refine ⟨⟨Qideal, hQprime⟩, ?_⟩
      apply PrimeSpectrum.ext; ext a
      constructor
      · rintro ⟨b, hb, hba⟩
        have hb_eq : b = a ^ 2 := hbc2_inj (by change φ b = φ (a ^ 2); rw [hba, map_pow])
        exact P.isPrime.mem_of_pow_mem 2 (hb_eq ▸ hb)
      · intro ha
        exact ⟨a ^ 2, by rw [sq]; exact P.asIdeal.mul_mem_left a ha, map_pow φ a 2⟩
    have hcomap_sq : ∀ (g : invAlg (ZMod 2)) (a : (ZMod 2) ⊗[ℤ] invAlg ℤ),
        φ a = g ^ 2 →
        PrimeSpectrum.comap φ '' (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum (invAlg (ZMod 2)))) =
          (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum ((ZMod 2) ⊗[ℤ] invAlg ℤ))) := by
      intro g a ha
      ext P
      simp only [Set.mem_image, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
      constructor
      · rintro ⟨Q, hQ, rfl⟩
        change φ a ∉ Q.asIdeal
        rw [ha]
        exact fun hpow => hQ (Q.isPrime.mem_of_pow_mem 2 hpow)
      · intro hPa
        obtain ⟨Q, hQ⟩ := hsurj_comap P
        refine ⟨Q, ?_, hQ⟩
        intro hgQ
        apply hPa
        rw [← hQ]
        change φ a ∈ Q.asIdeal
        rw [ha, sq]
        exact Q.asIdeal.mul_mem_left g hgQ
    have hbij : Function.Bijective (PrimeSpectrum.comap φ) := by
      constructor
      · intro Q₁ Q₂ hQ
        apply PrimeSpectrum.ext; ext g
        obtain ⟨a, ha⟩ := hsq_mem g
        have hiff : φ a ∈ Q₁.asIdeal ↔ φ a ∈ Q₂.asIdeal :=
          iff_of_eq (congrArg (fun P => a ∈ P.asIdeal) hQ)
        rw [ha] at hiff
        constructor
        · intro hg1
          exact Q₂.isPrime.mem_of_pow_mem 2 (hiff.mp (by rw [sq]; exact Q₁.asIdeal.mul_mem_left g hg1))
        · intro hg2
          exact Q₁.isPrime.mem_of_pow_mem 2 (hiff.mpr (by rw [sq]; exact Q₂.asIdeal.mul_mem_left g hg2))
      · exact hsurj_comap
    have hopen : IsOpenMap (PrimeSpectrum.comap φ) := by
      intro U hU
      rw [PrimeSpectrum.isOpen_iff] at hU
      rcases hU with ⟨s, hs⟩
      have hU_eq : U = ⋃ g ∈ s, (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum (invAlg (ZMod 2)))) := by
        ext Q
        simp only [Set.mem_iUnion, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
        constructor
        · intro hQ
          have : Q ∉ PrimeSpectrum.zeroLocus s := by rw [← hs]; exact not_not.mpr hQ
          rw [PrimeSpectrum.mem_zeroLocus] at this
          simpa [Set.not_subset] using this
        · rintro ⟨g, hgs, hgQ⟩
          by_contra hn
          have hmem : Q ∈ PrimeSpectrum.zeroLocus s := by rw [← hs]; exact hn
          rw [PrimeSpectrum.mem_zeroLocus] at hmem
          exact hgQ (hmem hgs)
      rw [hU_eq, Set.image_iUnion]
      refine isOpen_iUnion (fun g => ?_)
      rw [Set.image_iUnion]
      refine isOpen_iUnion (fun _ => ?_)
      obtain ⟨a, ha⟩ := hsq_mem g
      rw [hcomap_sq g a ha]
      exact (PrimeSpectrum.basicOpen a).isOpen
    exact { continuous := PrimeSpectrum.continuous_comap φ
            isOpenMap := hopen
            bijective := hbij }
  · -- Same L-points over every finite field L of characteristic 2
    intro L _ _ _
    have hchar2 : (2 : L) = 0 := by
      rw [show (2 : L) = algebraMap (ZMod 2) L 2 from (map_ofNat (algebraMap (ZMod 2) L) 2).symm,
          show (2 : ZMod 2) = 0 by decide, map_zero]
    have hfrob_bij : Function.Bijective (fun x : L => x ^ 2) := by
      have hinj : Function.Injective (fun x : L => x ^ 2) := by
        intro x y hxy
        dsimp only at hxy
        have hsub : (x - y) ^ 2 = 0 := by
          calc (x - y) ^ 2 = x ^ 2 - 2 * x * y + y ^ 2 := by ring
            _ = x ^ 2 + y ^ 2 := by rw [hchar2]; ring
            _ = y ^ 2 + y ^ 2 := by rw [hxy]
            _ = 2 * y ^ 2 := by ring
            _ = 0 := by rw [hchar2, zero_mul]
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsub)
      exact Finite.injective_iff_bijective.mp hinj
    constructor
    · intro ψ₁ ψ₂ hcomp
      apply AlgHom.ext; intro g
      obtain ⟨a, ha⟩ := hsq_mem g
      apply hfrob_bij.1
      change ψ₁ g ^ 2 = ψ₂ g ^ 2
      rw [← map_pow, ← map_pow, ← ha]
      exact AlgHom.congr_fun hcomp a
    · intro φ
      obtain ⟨r0, hr0⟩ := hfrob_bij.2 (φ (invLin 2 (mkInv2 (MvPolynomial.X 0 ^ 2))))
      obtain ⟨r1, hr1⟩ := hfrob_bij.2 (φ (invLin 2 (mkInv2 (MvPolynomial.X 1 ^ 2))))
      let liftPoly : MvPolynomial (Fin 2) (ZMod 2) →ₐ[ZMod 2] L :=
        MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then r0 else r1)
      let ψ : invAlg (ZMod 2) →ₐ[ZMod 2] L := liftPoly.comp (Subalgebra.val (invAlg (ZMod 2)))
      refine ⟨ψ, ?_⟩
      apply AlgHom.ext; intro t
      apply hfrob_bij.1
      change ψ (baseChangeAlg 2 t) ^ 2 = φ t ^ 2
      have hsq_eq : ∀ f : MvPolynomial (Fin 2) (ZMod 2),
          liftPoly f ^ 2 = φ (invLin 2 (mkInv2 (f ^ 2))) := by
        intro f
        induction f using MvPolynomial.induction_on with
        | C c =>
          have hC : invLin 2 (mkInv2 ((MvPolynomial.C c) ^ 2)) =
              algebraMap (ZMod 2) ((ZMod 2) ⊗[ℤ] invAlg ℤ) (c ^ 2) := by
            apply hbc2_inj
            rw [baseChange2_invLin_sq, AlgHom.commutes]
            exact Subtype.ext (by change MvPolynomial.C c ^ 2 = MvPolynomial.C (c ^ 2); rw [← map_pow])
          rw [hC, AlgHom.commutes, show liftPoly (MvPolynomial.C c) = algebraMap (ZMod 2) L c from
            MvPolynomial.aeval_C _ c, map_pow]
        | add p q hp hq =>
          have hsqL : liftPoly (p + q) ^ 2 = liftPoly p ^ 2 + liftPoly q ^ 2 := by
            rw [map_add]
            calc (liftPoly p + liftPoly q) ^ 2
                = liftPoly p ^ 2 + 2 * (liftPoly p * liftPoly q) + liftPoly q ^ 2 := by ring
              _ = liftPoly p ^ 2 + liftPoly q ^ 2 := by rw [hchar2, zero_mul, add_zero]
          have hsqR : mkInv2 ((p + q) ^ 2) = mkInv2 (p ^ 2) + mkInv2 (q ^ 2) :=
            Subtype.ext (char2_sq_add p q)
          rw [hsqL, hsqR, map_add, map_add, hp, hq]
        | mul_X p i hp =>
          have hxi : liftPoly (MvPolynomial.X i) ^ 2 =
              φ (invLin 2 (mkInv2 (MvPolynomial.X i ^ 2))) := by
            fin_cases i
            · simpa [liftPoly] using hr0
            · simpa [liftPoly] using hr1
          have hmul_inv : invLin 2 (mkInv2 ((p * MvPolynomial.X i) ^ 2)) =
              invLin 2 (mkInv2 (p ^ 2)) * invLin 2 (mkInv2 (MvPolynomial.X i ^ 2)) := by
            apply hbc2_inj
            rw [map_mul, baseChange2_invLin_sq, baseChange2_invLin_sq, baseChange2_invLin_sq]
            exact Subtype.ext (by change (p * MvPolynomial.X i) ^ 2 = p ^ 2 * MvPolynomial.X i ^ 2; ring)
          rw [map_mul, mul_pow, hmul_inv, map_mul, hp, hxi]
      have h := hsq_eq (baseChangeAlg 2 t).1
      have hmk : mkInv2 ((baseChangeAlg 2 t).1 ^ 2) = baseChangeAlg 2 (t ^ 2) := by
        apply Subtype.ext; rw [map_pow]; rfl
      rw [hmk, invLin_comp_baseChange 2 (t ^ 2), map_pow] at h
      exact h

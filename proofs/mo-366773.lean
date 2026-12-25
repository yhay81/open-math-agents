import OMAStatements.S_mo_366773
import Mathlib

open OMA.S_mo_366773

namespace OMA.P_mo_366773

private lemma castHom_trans {a b c : ℕ} (h1 : a ∣ b) (h2 : b ∣ c) (x : ZMod c) :
    ZMod.castHom h1 (ZMod a) (ZMod.castHom h2 (ZMod b) x) =
      ZMod.castHom (dvd_trans h1 h2) (ZMod a) x := by
  exact DFunLike.congr_fun (ZMod.castHom_comp h1 h2) x

private lemma torsionMap_intCast {m : ℕ} (hm : 0 < m) (k : ℤ) :
    torsionMap m (k : ZMod m) = (((k : ℚ) / (m : ℚ)) : AddCircle (1 : ℚ)) := by
  unfold torsionMap
  rw [dif_pos hm]
  set f : ℤ →+ AddCircle (1 : ℚ) :=
    { toFun := fun n : ℤ => (((n : ℚ) / (m : ℚ)) : AddCircle (1 : ℚ))
      map_zero' := by simp
      map_add' := fun a b => by push_cast; rw [add_div]; rfl }
  have hf : f m = 0 := by
    change (((m : ℤ) : ℚ) / (m : ℚ) : AddCircle (1 : ℚ)) = 0
    have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [Int.cast_natCast, div_self hm']
    exact AddCircle.coe_period (1 : ℚ)
  have h1 : (ZMod.lift m ⟨f, hf⟩) (1 : ZMod m) = (((1 : ℚ) / (m : ℚ)) : AddCircle (1 : ℚ)) := by
    have := ZMod.lift_coe m ⟨f, hf⟩ 1
    simpa [f] using this
  have hk : (k : ZMod m) = k • (1 : ZMod m) := (zsmul_one k).symm
  rw [hk, map_zsmul, h1, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
  congr 1
  ring

private lemma coe_addCircle_eq_zero_iff (q : ℚ) :
    (q : AddCircle (1 : ℚ)) = 0 ↔ ∃ z : ℤ, (z : ℚ) = q := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul, mul_one]

private lemma torsionMap_congr {a b : ℕ} (hab : a = b) (h : a ∣ b) (x : ZMod b) :
    torsionMap a (ZMod.castHom h (ZMod a) x) = torsionMap b x := by
  subst hab
  simp

private lemma torsionMap_injective {m : ℕ} (hm : 0 < m) :
    Function.Injective (torsionMap m) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hcast : ((x.val : ℤ) : ZMod m) = x := by simp
  rw [← hcast, torsionMap_intCast hm, coe_addCircle_eq_zero_iff] at hx
  rcases hx with ⟨z, hz⟩
  have hq : (x.val : ℚ) = (z : ℚ) * (m : ℚ) := by
    field_simp at hz
    push_cast at hz
    linarith
  have hi : (x.val : ℤ) = z * (m : ℤ) := by exact_mod_cast hq
  rw [← hcast, hi]
  simp

private lemma mulByHom_surjective {m : ℕ} (hm : 0 < m) :
    Function.Surjective (mulByHom m) := by
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  intro x
  refine QuotientAddGroup.induction_on x ?_
  intro q
  refine ⟨((q / (m : ℚ)) : AddCircle (1 : ℚ)), ?_⟩
  change m • ((q / (m : ℚ)) : AddCircle (1 : ℚ)) = (q : AddCircle (1 : ℚ))
  rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
  congr 1
  field_simp

private lemma torsionMap_range_eq_ker {m : ℕ} (hm : 0 < m) :
    (torsionMap m).range = (mulByHom m).ker := by
  have : NeZero m := ⟨hm.ne'⟩
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    change m • torsionMap m a = 0
    have hcast : ((a.val : ℤ) : ZMod m) = a := by simp
    rw [← hcast, torsionMap_intCast hm, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    rw [coe_addCircle_eq_zero_iff]
    refine ⟨(a.val : ℤ), ?_⟩
    push_cast
    field_simp
  · intro hx
    refine QuotientAddGroup.induction_on x ?_ hx
    intro q hq
    change m • (q : AddCircle (1 : ℚ)) = 0 at hq
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, coe_addCircle_eq_zero_iff] at hq
    rcases hq with ⟨z, hz⟩
    refine ⟨(z : ZMod m), ?_⟩
    rw [torsionMap_intCast hm]
    congr 1
    rw [div_eq_iff hm']
    linarith

private noncomputable def zmodEquivKer {m : ℕ} (hm : 0 < m) :
    ZMod m ≃+ (mulByHom m).ker :=
  (AddEquiv.ofBijective ((torsionMap m).rangeRestrict)
    ⟨fun _ _ h => torsionMap_injective hm (congrArg Subtype.val h),
     (torsionMap m).rangeRestrict_surjective⟩).trans
    (AddEquiv.addSubgroupCongr (torsionMap_range_eq_ker hm))

private lemma zmodEquivKer_symm_spec {m : ℕ} (hm : 0 < m) (x : (mulByHom m).ker) :
    torsionMap m ((zmodEquivKer hm).symm x) = x.1 :=
  congrArg Subtype.val ((zmodEquivKer hm).apply_symm_apply x)

private lemma torsionMap_compat {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (x : ZMod (m * d)) :
    d • torsionMap (m * d) x =
      torsionMap m (ZMod.castHom (dvd_mul_right m d) (ZMod m) x) := by
  have : NeZero (m * d) := ⟨(Nat.mul_pos hm hd).ne'⟩
  have hcast : ((x.val : ℤ) : ZMod (m * d)) = x := by simp
  rw [← hcast, torsionMap_intCast (Nat.mul_pos hm hd), ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
  rw [map_intCast, torsionMap_intCast hm]
  congr 1
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp

private lemma range_nsmul_eq_top_of_surj {A : Type*} [AddCommGroup A] {m : ℕ}
    (hsurj : Function.Surjective (nsmulAddMonoidHom m : A →+ A)) :
    (nsmulAddMonoidHom m : A →+ A).range = ⊤ :=
  AddMonoidHom.range_eq_top.mpr hsurj

private noncomputable def quotTopEquivPUnit {A : Type*} [AddCommGroup A] {H : AddSubgroup A}
    (h : H = ⊤) : (A ⧸ H) ≃+ PUnit where
  toFun _ := PUnit.unit
  invFun _ := 0
  left_inv x := by
    refine QuotientAddGroup.induction_on x ?_
    intro a
    symm
    rw [QuotientAddGroup.eq_zero_iff, h]
    trivial
  right_inv _ := rfl
  map_add' _ _ := rfl

private noncomputable def zQuotEquivZMod {m : ℕ} (hm : 0 < m) :
    (ℤ ⧸ (nsmulAddMonoidHom m : ℤ →+ ℤ).range) ≃+ ZMod m :=
  have : NeZero m := ⟨hm.ne'⟩
  let toZ : (ℤ ⧸ (nsmulAddMonoidHom m : ℤ →+ ℤ).range) →+ ZMod m :=
    QuotientAddGroup.lift (nsmulAddMonoidHom m : ℤ →+ ℤ).range (Int.castAddHom (ZMod m)) (by
      rintro _ ⟨k, rfl⟩
      simp [nsmulAddMonoidHom_apply, nsmul_eq_mul])
  AddEquiv.ofBijective toZ (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      refine QuotientAddGroup.induction_on x ?_ hx
      intro z hz
      change (z : ZMod m) = 0 at hz
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
      rcases hz with ⟨k, rfl⟩
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨k, by simp [nsmulAddMonoidHom_apply, nsmul_eq_mul]⟩
    · intro a
      refine ⟨QuotientAddGroup.mk (a.val : ℤ), ?_⟩
      change ((a.val : ℤ) : ZMod m) = a
      simp)

private noncomputable def kerProdEquiv {m : ℕ} (hm : 0 < m) :
    (nsmulAddMonoidHom m :
      (AddCircle (1 : ℚ) × AddCircle (1 : ℚ)) →+
      (AddCircle (1 : ℚ) × AddCircle (1 : ℚ))).ker ≃+ ZMod m × ZMod m :=
  let e : (nsmulAddMonoidHom m :
      (AddCircle (1 : ℚ) × AddCircle (1 : ℚ)) →+
      (AddCircle (1 : ℚ) × AddCircle (1 : ℚ))).ker ≃+
      (mulByHom m).ker × (mulByHom m).ker :=
    { toFun := fun p =>
        (⟨p.1.1, congrArg Prod.fst p.2⟩,
         ⟨p.1.2, congrArg Prod.snd p.2⟩)
      invFun := fun q =>
        ⟨(q.1.1, q.2.1), Prod.ext q.1.2 q.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  e.trans ((zmodEquivKer hm).symm.prodCongr (zmodEquivKer hm).symm)

private noncomputable def invLimTorsionEquivZMod {l : ℕ} (hl : 0 < l) :
    invLimTorsion l ≃+ invLimZMod l :=
  let hpos : ∀ n : ℕ, 0 < l ^ n := fun n => pow_pos hl n
  let fwd : invLimTorsion l → invLimZMod l := fun f =>
    ⟨fun n => (zmodEquivKer (hpos n)).symm (f.1 n), fun n => by
      apply torsionMap_injective (hpos n)
      have hcompat := torsionMap_compat (hpos n) hl
        (ZMod.castHom (dvd_of_eq (pow_succ l n).symm) (ZMod (l ^ n * l))
          ((zmodEquivKer (hpos (n + 1))).symm (f.1 (n + 1))))
      have hcast_eq :
          ZMod.castHom (pow_dvd_pow l (Nat.le_succ n)) (ZMod (l ^ n))
            ((zmodEquivKer (hpos (n + 1))).symm (f.1 (n + 1))) =
          ZMod.castHom (dvd_mul_right (l ^ n) l) (ZMod (l ^ n))
            (ZMod.castHom (dvd_of_eq (pow_succ l n).symm) (ZMod (l ^ n * l))
              ((zmodEquivKer (hpos (n + 1))).symm (f.1 (n + 1)))) :=
        (castHom_trans (dvd_mul_right (l ^ n) l) (dvd_of_eq (pow_succ l n).symm) _).symm
      have hsucc :
          torsionMap (l ^ n * l)
            (ZMod.castHom (dvd_of_eq (pow_succ l n).symm) (ZMod (l ^ n * l))
              ((zmodEquivKer (hpos (n + 1))).symm (f.1 (n + 1)))) =
          (f.1 (n + 1)).1 := by
        rw [torsionMap_congr (pow_succ l n).symm (dvd_of_eq (pow_succ l n).symm)]
        exact zmodEquivKer_symm_spec (hpos (n + 1)) (f.1 (n + 1))
      rw [hcast_eq, ← hcompat, hsucc, f.2 n]
      exact (zmodEquivKer_symm_spec (hpos n) (f.1 n)).symm⟩
  let bwd : invLimZMod l → invLimTorsion l := fun g =>
    ⟨fun n => zmodEquivKer (hpos n) (g.1 n), fun n => by
      change l • torsionMap (l ^ (n + 1)) (g.1 (n + 1)) = torsionMap (l ^ n) (g.1 n)
      have hprev := torsionMap_compat (hpos n) hl
        (ZMod.castHom (dvd_of_eq (pow_succ l n).symm) (ZMod (l ^ n * l)) (g.1 (n + 1)))
      rw [torsionMap_congr (pow_succ l n).symm (dvd_of_eq (pow_succ l n).symm),
          castHom_trans (dvd_mul_right (l ^ n) l) (dvd_of_eq (pow_succ l n).symm)] at hprev
      rw [hprev]
      exact congrArg (torsionMap (l ^ n)) (g.2 n)⟩
  { toFun := fwd
    invFun := bwd
    left_inv := fun f => Subtype.ext (funext fun n => (zmodEquivKer (hpos n)).apply_symm_apply (f.1 n))
    right_inv := fun g => Subtype.ext (funext fun n => (zmodEquivKer (hpos n)).symm_apply_apply (g.1 n))
    map_add' := fun f₁ f₂ => Subtype.ext (funext fun n => map_add (zmodEquivKer (hpos n)).symm (f₁.1 n) (f₂.1 n)) }

private noncomputable def kerMulCoprimeEquiv {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hc : Nat.Coprime m₁ m₂) :
    (mulByHom (m₁ * m₂)).ker ≃+ (mulByHom m₁).ker × (mulByHom m₂).ker :=
  ((zmodEquivKer (Nat.mul_pos hm₁ hm₂)).symm.trans
    (ZMod.chineseRemainder hc).toAddEquiv).trans
    ((zmodEquivKer hm₁).prodCongr (zmodEquivKer hm₂))

private lemma torsion_compat_dvd {m M : ℕ} (hm : 0 < m) (hM : 0 < M) (hdvd : m ∣ M)
    (x : ZMod M) :
    (M / m) • torsionMap M x = torsionMap m (ZMod.castHom hdvd (ZMod m) x) := by
  have hd_pos : 0 < M / m := Nat.div_pos (Nat.le_of_dvd hM hdvd) hm
  have hmul : m * (M / m) = M := Nat.mul_div_cancel' hdvd
  have hc := torsionMap_compat hm hd_pos (ZMod.castHom (dvd_of_eq hmul) (ZMod (m * (M / m))) x)
  rw [torsionMap_congr hmul (dvd_of_eq hmul),
      castHom_trans (dvd_mul_right m (M / m)) (dvd_of_eq hmul)] at hc
  exact hc

private lemma zmod_eq_zero_of_primePow_dvd {m : ℕ} (hm : 0 < m) (x : ZMod m)
    (h : ∀ p : ℕ, p.Prime → ∀ hpe : p ^ m.factorization p ∣ m,
      ZMod.castHom hpe (ZMod (p ^ m.factorization p)) x = 0) : x = 0 := by
  have : NeZero m := ⟨hm.ne'⟩
  have hprod_eq : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m := by
    have := Nat.prod_factorization_pow_eq_self hm.ne'
    simpa [Finsupp.prod, Nat.support_factorization] using this
  have hprod_dvd_aux : ∀ s : Finset ℕ, s ⊆ m.primeFactors →
      (∏ p ∈ s, p ^ m.factorization p) ∣ x.val := by
    intro s
    induction s using Finset.cons_induction with
    | empty => intro _; exact one_dvd _
    | cons p s hps ih =>
      intro hsub
      rw [Finset.prod_cons]
      have hp_mem : p ∈ m.primeFactors := hsub (Finset.mem_cons_self p s)
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hpe : p ^ m.factorization p ∣ m := Nat.ordProj_dvd m p
      have hred := h p hpp hpe
      have hcast_val : ZMod.castHom hpe (ZMod (p ^ m.factorization p)) x =
          ((x.val : ℕ) : ZMod (p ^ m.factorization p)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val x]
        exact map_natCast _ _
      have hp_dvd : p ^ m.factorization p ∣ x.val :=
        (ZMod.natCast_eq_zero_iff x.val (p ^ m.factorization p)).mp (hcast_val.symm.trans hred)
      have hs_dvd : (∏ q ∈ s, q ^ m.factorization q) ∣ x.val :=
        ih (fun q hq => hsub (Finset.mem_cons_of_mem hq))
      have hcop : Nat.Coprime (p ^ m.factorization p) (∏ q ∈ s, q ^ m.factorization q) := by
        refine Nat.Coprime.prod_right (fun q hq => ?_)
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors (hsub (Finset.mem_cons_of_mem hq))
        have hpq : p ≠ q := fun heq => hps (heq ▸ hq)
        exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hpp hqp).mpr hpq)
      exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hs_dvd
  have hprod_dvd : (∏ p ∈ m.primeFactors, p ^ m.factorization p) ∣ x.val :=
    hprod_dvd_aux m.primeFactors (Finset.Subset.refl _)
  have hm_dvd : m ∣ x.val := by rwa [hprod_eq] at hprod_dvd
  have hval0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hm_dvd (ZMod.val_lt x)
  have hv := ZMod.natCast_zmod_val x
  rw [hval0, Nat.cast_zero] at hv
  exact hv.symm

private noncomputable def profiniteEquivProd :
    invLimAllTorsion ≃+ ∀ p : Nat.Primes, invLimTorsion p.1 :=
  let primePow (p : Nat.Primes) (n : ℕ) : ℕ+ := ⟨p.1 ^ n, pow_pos p.2.pos n⟩
  let toCoord (f : invLimAllTorsion) (p : Nat.Primes) : invLimTorsion p.1 :=
    ⟨fun n => f.1 (primePow p n), fun n => by
      have hdvd : (primePow p n).1 ∣ (primePow p (n + 1)).1 := pow_dvd_pow p.1 (Nat.le_succ n)
      have hdiv : (primePow p (n + 1)).1 / (primePow p n).1 = p.1 := by
        change p.1 ^ (n + 1) / p.1 ^ n = p.1
        rw [pow_succ, Nat.mul_div_cancel_left _ (pow_pos p.2.pos n)]
      have hf := f.2 (primePow p n) (primePow p (n + 1)) hdvd
      rw [hdiv] at hf
      exact hf⟩
  let fwd : invLimAllTorsion →+ ∀ p : Nat.Primes, invLimTorsion p.1 :=
    { toFun := toCoord
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  AddEquiv.ofBijective fwd (by
    constructor
    · intro f₁ f₂ hfeq
      have hdiff : ∀ p : Nat.Primes, ∀ n : ℕ, (f₁.1 (primePow p n)).1 = (f₂.1 (primePow p n)).1 :=
        fun p n => congrArg Subtype.val (congrArg (fun g => g.1 n) (congrFun hfeq p))
      apply Subtype.ext; funext m
      apply Subtype.ext
      set x : ZMod m.1 :=
        (zmodEquivKer m.2).symm (f₁.1 m) - (zmodEquivKer m.2).symm (f₂.1 m)
      have hx0 : x = 0 := by
        refine zmod_eq_zero_of_primePow_dvd m.2 x (fun p hp hpe => ?_)
        set pe : ℕ+ := primePow ⟨p, hp⟩ (m.1.factorization p)
        apply torsionMap_injective pe.2
        rw [map_zero, map_sub, map_sub,
            ← torsion_compat_dvd pe.2 m.2 hpe, ← torsion_compat_dvd pe.2 m.2 hpe,
            zmodEquivKer_symm_spec m.2 (f₁.1 m), zmodEquivKer_symm_spec m.2 (f₂.1 m),
            f₁.2 pe m hpe, f₂.2 pe m hpe, hdiff ⟨p, hp⟩ (m.1.factorization p), sub_self]
      have heq_zmod : (zmodEquivKer m.2).symm (f₁.1 m) = (zmodEquivKer m.2).symm (f₂.1 m) :=
        sub_eq_zero.mp hx0
      exact congrArg Subtype.val ((zmodEquivKer m.2).symm.injective heq_zmod)
    · intro g
      have hexists : ∀ k : ℕ, (hk : 0 < k) → ∃ x : ZMod k,
          ∀ p : Nat.Primes, ∀ n : ℕ, ∀ hpn : p.1 ^ n ∣ k,
            ZMod.castHom hpn (ZMod (p.1 ^ n)) x =
              (zmodEquivKer (pow_pos p.2.pos n)).symm ((g p).1 n) := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro hk
          by_cases hk1 : k = 1
          · subst hk1
            refine ⟨0, fun p n hpn => ?_⟩
            have h1 : p.1 ^ n = 1 := Nat.eq_one_of_dvd_one hpn
            have : Subsingleton (ZMod (p.1 ^ n)) := by rw [h1]; infer_instance
            exact Subsingleton.elim _ _
          · set q := Nat.minFac k
            have hq : q.Prime := Nat.minFac_prime hk1
            set e := k.factorization q
            have he_pos : 0 < e := hq.factorization_pos_of_dvd hk.ne' (Nat.minFac_dvd k)
            set a := q ^ e
            set b := k / a
            have ha_dvd : a ∣ k := Nat.ordProj_dvd k q
            have hmul : a * b = k := Nat.mul_div_cancel' ha_dvd
            have ha_pos : 0 < a := pow_pos hq.pos e
            have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hk ha_dvd) ha_pos
            have ha_gt1 : 1 < a := Nat.one_lt_pow he_pos.ne' hq.one_lt
            have hb_lt : b < k := by rw [← hmul]; exact lt_mul_of_one_lt_left hb_pos ha_gt1
            have hcop : Nat.Coprime a b := by
              refine Nat.Coprime.pow_left e ?_
              rw [Nat.Prime.coprime_iff_not_dvd hq]
              intro hqb
              have : q ^ (e + 1) ∣ k := by
                rw [← hmul, pow_succ]
                exact Nat.mul_dvd_mul_left a hqb
              have hle : e + 1 ≤ k.factorization q :=
                (hq.pow_dvd_iff_le_factorization hk.ne').mp this
              omega
            obtain ⟨xb, hxb⟩ := ih b hb_lt hb_pos
            set xa : ZMod a := (zmodEquivKer ha_pos).symm ((g ⟨q, hq⟩).1 e)
            set xab : ZMod (a * b) := (ZMod.chineseRemainder hcop).symm (xa, xb)
            set x : ZMod k := ZMod.castHom (dvd_of_eq hmul.symm) (ZMod k) xab
            refine ⟨x, ?_⟩
            intro p n hpn
            by_cases hpq : p.1 = q
            · have hp_eq : p = ⟨q, hq⟩ := Subtype.ext hpq
              subst hp_eq
              have hn_le : n ≤ e := (hq.pow_dvd_iff_le_factorization hk.ne').mp hpn
              have hpn_a : q ^ n ∣ a := pow_dvd_pow q hn_le
              have hx_a : ZMod.castHom hpn_a (ZMod (q ^ n)) xa =
                  (zmodEquivKer (pow_pos hq.pos n)).symm ((g ⟨q, hq⟩).1 n) := by
                have hcompat_g : ∀ d : ℕ, ∀ hnd : n ≤ d,
                    ZMod.castHom (pow_dvd_pow q hnd) (ZMod (q ^ n))
                      ((zmodEquivKer (pow_pos hq.pos d)).symm ((g ⟨q, hq⟩).1 d)) =
                    (zmodEquivKer (pow_pos hq.pos n)).symm ((g ⟨q, hq⟩).1 n) := by
                  intro d hnd
                  have hg_step : ∀ t : ℕ,
                      ZMod.castHom (pow_dvd_pow q (Nat.le_succ t)) (ZMod (q ^ t))
                        ((zmodEquivKer (pow_pos hq.pos (t + 1))).symm ((g ⟨q, hq⟩).1 (t + 1))) =
                      (zmodEquivKer (pow_pos hq.pos t)).symm ((g ⟨q, hq⟩).1 t) :=
                    fun t => ((invLimTorsionEquivZMod hq.pos) (g ⟨q, hq⟩)).2 t
                  induction d, hnd using Nat.le_induction with
                  | base => simp
                  | succ t hnt iht =>
                    rw [← castHom_trans (pow_dvd_pow q hnt) (pow_dvd_pow q (Nat.le_succ t))]
                    rw [hg_step t, iht]
                exact hcompat_g e hn_le
              have hred_xa : ZMod.castHom ha_dvd (ZMod a) x = xa := by
                rw [castHom_trans ha_dvd (dvd_of_eq hmul.symm)]
                have h := congrArg Prod.fst ((ZMod.chineseRemainder hcop).apply_symm_apply (xa, xb))
                simpa [ZMod.chineseRemainder, ZMod.castHom_apply, xab] using h
              rw [← hx_a, ← hred_xa, castHom_trans hpn_a ha_dvd]
            · have hcop_p_a : Nat.Coprime (p.1 ^ n) a :=
                Nat.Coprime.pow _ _ ((Nat.coprime_primes p.2 hq).mpr hpq)
              have hpn_b : p.1 ^ n ∣ b := by
                rw [← hmul] at hpn
                exact hcop_p_a.dvd_of_dvd_mul_left hpn
              have hb_k : b ∣ k := by rw [← hmul]; exact dvd_mul_left b a
              have hred_xb : ZMod.castHom hb_k (ZMod b) x = xb := by
                rw [castHom_trans hb_k (dvd_of_eq hmul.symm)]
                have h := congrArg Prod.snd ((ZMod.chineseRemainder hcop).apply_symm_apply (xa, xb))
                simpa [ZMod.chineseRemainder, ZMod.castHom_apply, xab] using h
              rw [← hxb p n hpn_b, ← hred_xb, castHom_trans hpn_b hb_k]
      choose x hx using fun m : ℕ+ => hexists m.1 m.2
      refine ⟨⟨fun m => zmodEquivKer m.2 (x m), fun m M hdvd => ?_⟩, ?_⟩
      · change (M.1 / m.1) • torsionMap M.1 (x M) = torsionMap m.1 (x m)
        rw [torsion_compat_dvd m.2 M.2 hdvd]
        congr 1
        apply sub_eq_zero.mp
        refine zmod_eq_zero_of_primePow_dvd m.2 _ (fun p hp hpe_m => ?_)
        have hpe_M : p ^ m.1.factorization p ∣ M.1 := dvd_trans hpe_m hdvd
        rw [map_sub, castHom_trans hpe_m hdvd,
            hx M ⟨p, hp⟩ (m.1.factorization p) hpe_M,
            hx m ⟨p, hp⟩ (m.1.factorization p) hpe_m, sub_self]
      · funext p
        apply Subtype.ext; funext n
        apply Subtype.ext
        change torsionMap (p.1 ^ n) (x (primePow p n)) = ((g p).1 n).1
        have h := hx (primePow p n) p n (dvd_refl _)
        rw [ZMod.castHom_self, RingHom.id_apply] at h
        rw [h]
        exact zmodEquivKer_symm_spec (pow_pos p.2.pos n) ((g p).1 n))

end OMA.P_mo_366773

open OMA.P_mo_366773

theorem OMA.solution : type_of% @OMA.S_mo_366773.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    exact ⟨torsionMap_injective hm, mulByHom_surjective hm, torsionMap_range_eq_ker hm⟩
  · intro m d hm hd x
    exact torsionMap_compat hm hd x
  · intro m hm
    have hsurj : Function.Surjective (mulByHom m) := mulByHom_surjective hm
    have hsurj2 : Function.Surjective
        (nsmulAddMonoidHom m :
          (AddCircle (1 : ℚ) × AddCircle (1 : ℚ)) →+
          (AddCircle (1 : ℚ) × AddCircle (1 : ℚ))) := by
      rintro ⟨a, b⟩
      obtain ⟨a', ha'⟩ := hsurj a
      obtain ⟨b', hb'⟩ := hsurj b
      exact ⟨(a', b'), Prod.ext ha' hb'⟩
    exact ⟨⟨zQuotEquivZMod hm⟩,
           ⟨kerProdEquiv hm⟩,
           ⟨quotTopEquivPUnit (range_nsmul_eq_top_of_surj hsurj2)⟩,
           ⟨(zmodEquivKer hm).symm⟩,
           ⟨quotTopEquivPUnit (range_nsmul_eq_top_of_surj hsurj)⟩⟩
  · intro l hl
    exact ⟨invLimTorsionEquivZMod hl.pos⟩
  · intro m₁ m₂ hm₁ hm₂ hc
    exact ⟨kerMulCoprimeEquiv hm₁ hm₂ hc⟩
  · exact ⟨profiniteEquivProd⟩

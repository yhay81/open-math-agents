import OMAStatements.S_mo_428437
import Mathlib

open OMA.S_mo_428437
open Polynomial

section Helpers

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [HenselianLocalRing O]

private noncomputable def tamePolyO (π : O) (n : ℕ) (u : Oˣ) : O[X] :=
  X ^ n - C ((u : O) * π)

private lemma tamePoly_eq_map (π : O) (n : ℕ) (u : Oˣ) :
    tamePoly O π n u = (tamePolyO π n u).map (algebraMap O (FractionRing O)) := by
  simp [tamePoly, tamePolyO]

private lemma tamePolyO_monic (π : O) {n : ℕ} (hn : 1 ≤ n) (u : Oˣ) :
    (tamePolyO π n u).Monic :=
  monic_X_pow_sub (lt_of_le_of_lt degree_C_le (by exact_mod_cast (by omega : 0 < n)))

private lemma tamePolyO_natDegree (π : O) {n : ℕ} (hn : 1 ≤ n) (u : Oˣ) :
    (tamePolyO π n u).natDegree = n := by
  unfold tamePolyO
  have hlt : (C ((u : O) * π) : O[X]).natDegree < (X ^ n : O[X]).natDegree := by
    rw [natDegree_C, natDegree_X_pow]; omega
  rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

private lemma tamePoly_monic (π : O) {n : ℕ} (hn : 1 ≤ n) (u : Oˣ) :
    (tamePoly O π n u).Monic := by
  rw [tamePoly_eq_map]
  exact (tamePolyO_monic π hn u).map _

private lemma tamePoly_natDegree (π : O) {n : ℕ} (hn : 1 ≤ n) (u : Oˣ) :
    (tamePoly O π n u).natDegree = n := by
  rw [tamePoly_eq_map, (tamePolyO_monic π hn u).natDegree_map, tamePolyO_natDegree π hn u]

private lemma tamePolyO_isEisenstein {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) (u : Oˣ) :
    (tamePolyO π n u).IsEisensteinAt (Ideal.span {π}) := by
  have hdeg : (tamePolyO π n u).natDegree = n := tamePolyO_natDegree π hn u
  have hlead : (tamePolyO π n u).leadingCoeff = 1 := (tamePolyO_monic π hn u).leadingCoeff
  refine ⟨?_, ?_, ?_⟩
  · rw [hlead]
    intro hmem
    rw [Ideal.mem_span_singleton] at hmem
    exact hπ.not_isUnit (isUnit_of_dvd_one hmem)
  · intro k hk
    rw [hdeg] at hk
    unfold tamePolyO
    rw [coeff_sub, coeff_X_pow, if_neg (Nat.ne_of_lt hk), zero_sub, coeff_C]
    split_ifs
    · exact neg_mem (Ideal.mem_span_singleton.mpr ⟨u, by ring⟩)
    · simp
  · unfold tamePolyO
    rw [coeff_sub, coeff_X_pow, if_neg (by omega : 0 ≠ n), zero_sub, coeff_C_zero,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro hdvd
    have h1 : π ^ 2 ∣ (u : O) * π := dvd_neg.mp hdvd
    rcases h1 with ⟨r, hr⟩
    have hmul : π * (u : O) = π * (π * r) := by
      calc π * (u : O) = (u : O) * π := by ring
        _ = π ^ 2 * r := hr
        _ = π * (π * r) := by ring
    have h2 : (u : O) = π * r := mul_left_cancel₀ hπ.ne_zero hmul
    have hu_unit : IsUnit (u : O) := u.isUnit
    rw [h2] at hu_unit
    exact hπ.not_isUnit (isUnit_of_mul_isUnit_left hu_unit)

private lemma tamePoly_irred {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) (u : Oˣ) :
    Irreducible (tamePoly O π n u) := by
  have hprime : (Ideal.span {π}).IsPrime := Ideal.span_singleton_prime hπ.ne_zero |>.mpr hπ.prime
  have hmon : (tamePolyO π n u).Monic := tamePolyO_monic π hn u
  have hirrO : Irreducible (tamePolyO π n u) :=
    (tamePolyO_isEisenstein hπ hn u).irreducible hprime hmon.isPrimitive
      (by rw [tamePolyO_natDegree π hn u]; omega)
  rw [tamePoly_eq_map]
  exact (hmon.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := FractionRing O)).mp hirrO

private lemma tamePoly_separable {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n)
    (hnU : IsUnit (n : O)) (u : Oˣ) :
    (tamePoly O π n u).Separable := by
  have hprime_ne : algebraMap O (FractionRing O) ((u : O) * π) ≠ 0 := by
    intro h0
    have : (u : O) * π = 0 :=
      IsFractionRing.injective O (FractionRing O) (by simpa using h0)
    exact mul_ne_zero u.ne_zero hπ.ne_zero this
  have hnF : (n : FractionRing O) ≠ 0 := by
    have : IsUnit (n : FractionRing O) := by
      simpa using hnU.map (algebraMap O (FractionRing O))
    exact this.ne_zero
  rw [Polynomial.Separable]
  have hderiv : (tamePoly O π n u).derivative = C (n : FractionRing O) * X ^ (n - 1) := by
    rw [tamePoly, derivative_sub, derivative_X_pow, derivative_C, sub_zero, C_eq_natCast]
  rw [hderiv]
  apply IsCoprime.mul_right
  · refine ⟨0, C ((n : FractionRing O)⁻¹), ?_⟩
    rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hnF, C_1]
  · apply IsCoprime.pow_right
    set c : FractionRing O := algebraMap O (FractionRing O) ((u : O) * π)
    refine ⟨-C c⁻¹, C c⁻¹ * X ^ (n - 1), ?_⟩
    have hxn : (X : (FractionRing O)[X]) ^ n = X * X ^ (n - 1) := by
      conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
    change -C c⁻¹ * (X ^ n - C c) + C c⁻¹ * X ^ (n - 1) * X = 1
    rw [hxn]
    have hc1 : C c⁻¹ * C c = (1 : (FractionRing O)[X]) := by
      rw [← map_mul, inv_mul_cancel₀ hprime_ne, map_one]
    calc -C c⁻¹ * (X * X ^ (n - 1) - C c) + C c⁻¹ * X ^ (n - 1) * X
        = C c⁻¹ * C c := by ring
      _ = 1 := hc1

private lemma tame_aeval_root_eq_zero (π : O) (n : ℕ) (u : Oˣ) :
    aeval (AdjoinRoot.root (tamePoly O π n u)) (tamePoly O π n u) = 0 := by
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

private lemma tame_root_pow (π : O) (n : ℕ) (u : Oˣ) :
    (AdjoinRoot.root (tamePoly O π n u)) ^ n =
      algebraMap O (AdjoinRoot (tamePoly O π n u)) ((u : O) * π) := by
  have hr := tame_aeval_root_eq_zero π n u
  rw [tamePoly, map_sub, map_pow, aeval_X, aeval_C] at hr
  have h1 := sub_eq_zero.mp hr
  rw [IsScalarTower.algebraMap_apply O (FractionRing O)]
  exact h1

private lemma tame_root_isIntegral (π : O) {n : ℕ} (hn : 1 ≤ n) (u : Oˣ) :
    IsIntegral O (AdjoinRoot.root (tamePoly O π n u)) := by
  refine ⟨tamePolyO π n u, tamePolyO_monic π hn u, ?_⟩
  change aeval (AdjoinRoot.root (tamePoly O π n u)) (tamePolyO π n u) = 0
  rw [← Polynomial.aeval_map_algebraMap (FractionRing O), ← tamePoly_eq_map]
  exact tame_aeval_root_eq_zero π n u

private lemma tame_isSeparable_ext {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n)
    (hnU : IsUnit (n : O)) (u : Oˣ) :
    letI : Fact (Irreducible (tamePoly O π n u)) := ⟨tamePoly_irred hπ hn u⟩
    Algebra.IsSeparable (FractionRing O) (TameExt O π n u) := by
  letI : Fact (Irreducible (tamePoly O π n u)) := ⟨tamePoly_irred hπ hn u⟩
  have hmon : (tamePoly O π n u).Monic := tamePoly_monic π hn u
  set α : TameExt O π n u := AdjoinRoot.root (tamePoly O π n u)
  have hminK : minpoly (FractionRing O) α = tamePoly O π n u := by
    rw [show α = AdjoinRoot.root (tamePoly O π n u) from rfl,
        AdjoinRoot.minpoly_root hmon.ne_zero, hmon.leadingCoeff, inv_one, map_one, mul_one]
  have hα_sep : IsSeparable (FractionRing O) α := by
    change (minpoly (FractionRing O) α).Separable
    rw [hminK]; exact tamePoly_separable hπ hn hnU u
  have hsep_adj : Algebra.IsSeparable (FractionRing O)
      (IntermediateField.adjoin (FractionRing O) ({α} : Set (TameExt O π n u))) :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable (F := FractionRing O)
      (S := ({α} : Set (TameExt O π n u)))).mpr (by rintro y rfl; exact hα_sep)
  constructor
  intro x
  have hx_mem : x ∈ IntermediateField.adjoin (FractionRing O) ({α} : Set (TameExt O π n u)) := by
    induction x using AdjoinRoot.induction_on with
    | ih p =>
      rw [← AdjoinRoot.aeval_eq]
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | monomial k a =>
        rw [aeval_monomial]
        exact mul_mem (IntermediateField.algebraMap_mem _ a)
          (pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton α)) k)
  have hs : IsSeparable (FractionRing O)
      (⟨x, hx_mem⟩ : IntermediateField.adjoin (FractionRing O) ({α} : Set (TameExt O π n u))) :=
    hsep_adj.isSeparable' ⟨x, hx_mem⟩
  change (minpoly (FractionRing O) x).Separable
  have hmeq : minpoly (FractionRing O) x =
      minpoly (FractionRing O) (⟨x, hx_mem⟩ :
        IntermediateField.adjoin (FractionRing O) ({α} : Set (TameExt O π n u))) :=
    (minpoly.algHom_eq
      (IntermediateField.adjoin (FractionRing O) ({α} : Set (TameExt O π n u))).val
      Subtype.val_injective ⟨x, hx_mem⟩)
  rw [hmeq]
  exact hs

private lemma residueUnitsHom_surj : Function.Surjective (residueUnitsHom O) := by
  intro y
  obtain ⟨x, hx⟩ := (IsLocalRing.residue_surjective (R := O)) (y : IsLocalRing.ResidueField O)
  have hux : IsUnit x := by
    by_contra hnu
    have hm : x ∈ IsLocalRing.maximalIdeal O :=
      (IsLocalRing.mem_maximalIdeal x).mpr (mem_nonunits_iff.mpr hnu)
    have h0 : IsLocalRing.residue O x = 0 := (IsLocalRing.residue_eq_zero_iff x).mpr hm
    rw [hx] at h0
    exact y.ne_zero h0
  refine ⟨hux.unit, Units.ext ?_⟩
  simpa [residueUnitsHom] using hx

private lemma exists_unique_nth_root_of_res {n : ℕ} (hn : 1 ≤ n) (hnU : IsUnit (n : O))
    {a : O} (ha : IsUnit a) {b0 : IsLocalRing.ResidueField O}
    (hb0 : b0 ^ n = IsLocalRing.residue O a) :
    ∃! b : O, b ^ n = a ∧ IsLocalRing.residue O b = b0 := by
  have htfae := (HenselianLocalRing.TFAE O).out 0 1
  have hH := htfae.mp inferInstance
  let f : O[X] := X ^ n - C a
  have hf_mon : f.Monic :=
    monic_X_pow_sub (lt_of_le_of_lt degree_C_le (by exact_mod_cast (by omega : 0 < n)))
  have hb0_ne : b0 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : n ≠ 0)] at hb0
    have hres_u : IsUnit (IsLocalRing.residue O a) := ha.map _
    exact hres_u.ne_zero hb0.symm
  have hn_res : (n : IsLocalRing.ResidueField O) ≠ 0 := by
    have : IsUnit (n : IsLocalRing.ResidueField O) := by
      simpa using hnU.map (IsLocalRing.residue O)
    exact this.ne_zero
  have hf_root : aeval b0 f = 0 := by simp [f, hb0]
  have hf_deriv : aeval b0 f.derivative ≠ 0 := by
    simp only [f, derivative_sub, derivative_X_pow, derivative_C, sub_zero, map_mul,
      map_natCast, map_pow, aeval_X]
    exact mul_ne_zero hn_res (pow_ne_zero _ hb0_ne)
  obtain ⟨b, hb_root, hb_res⟩ := hH f hf_mon b0 hf_root hf_deriv
  have hbn : b ^ n = a := sub_eq_zero.mp (by simpa [f, IsRoot.def] using hb_root)
  refine ⟨b, ⟨hbn, hb_res⟩, ?_⟩
  rintro c ⟨hcn, hc_res⟩
  have hsub : ¬ IsUnit (b - c) := by
    rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal,
        ← IsLocalRing.residue_eq_zero_iff, map_sub, hb_res, hc_res, sub_self]
  have hb_u : IsUnit b := by
    by_contra hnu
    have hm : b ∈ IsLocalRing.maximalIdeal O :=
      (IsLocalRing.mem_maximalIdeal b).mpr (mem_nonunits_iff.mpr hnu)
    exact hb0_ne (by rw [← hb_res]; exact (IsLocalRing.residue_eq_zero_iff b).mpr hm)
  have hderiv_u : IsUnit (f.derivative.eval b) := by
    simp only [f, derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul,
      eval_C, eval_pow, eval_X]
    exact hnU.mul (hb_u.pow _)
  exact (IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub hb_root (by simp [f, hcn]) hsub hderiv_u).symm

private lemma card_ker_pow_eq_gcd {G : Type*} [CommGroup G] [IsCyclic G] [Fintype G]
    {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (powMonoidHom n : G →* G).ker = Nat.gcd n (Fintype.card G) := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf g = Fintype.card G := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
  let d := Nat.gcd n (Fintype.card G)
  let q := Fintype.card G / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
  have hd_dvd : d ∣ Fintype.card G := Nat.gcd_dvd_right n _
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd (Fintype.card_pos) hd_dvd) hd_pos
  have hmul : d * q = Fintype.card G := Nat.mul_div_cancel' hd_dvd
  have hker_iff : ∀ x : G, x ∈ (powMonoidHom n : G →* G).ker ↔ ∃ t : Fin d, x = (g ^ q) ^ t.1 := by
    intro x
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
    constructor
    · intro hx
      change (g ^ m) ^ n = 1 at hx
      rw [← zpow_natCast, ← zpow_mul, orderOf_dvd_iff_zpow_eq_one.symm, hord] at hx
      have hdiv : (q : ℤ) ∣ m := by
        have : ((d * q : ℕ) : ℤ) ∣ m * (n : ℤ) := by rw [hmul]; exact hx
        rw [Nat.cast_mul] at this
        have hd_n : d ∣ n := Nat.gcd_dvd_left n _
        have hcop : Nat.Coprime q (n / d) :=
          (Nat.coprime_div_gcd_div_gcd (m := n) (n := Fintype.card G) hd_pos).symm
        have hdiv1 : (q : ℤ) ∣ m * ((n / d : ℕ) : ℤ) := by
          have hnd : (n : ℤ) = (d : ℤ) * ((n / d : ℕ) : ℤ) := by
            exact_mod_cast (Nat.mul_div_cancel' hd_n).symm
          rw [hnd] at this
          have : (d : ℤ) * (q : ℤ) ∣ (d : ℤ) * (m * ((n / d : ℕ) : ℤ)) := by
            convert this using 1; ring
          exact Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hd_pos.ne') this
        exact IsCoprime.dvd_of_dvd_mul_right (by exact_mod_cast hcop.isCoprime) hdiv1
      rcases hdiv with ⟨s, hs⟩
      let r : ℕ := (s % (d : ℤ)).toNat
      have hr_lt : r < d := by
        have h1 : 0 ≤ s % (d : ℤ) := Int.emod_nonneg s (by exact_mod_cast hd_pos.ne')
        have h2 : s % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos s (by exact_mod_cast hd_pos)
        omega
      refine ⟨⟨r, hr_lt⟩, ?_⟩
      have hsr : (r : ℤ) = s % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg s (by exact_mod_cast hd_pos.ne'))
      have hs_eq : s = (d : ℤ) * (s / (d : ℤ)) + (r : ℤ) := by
        rw [hsr]; exact (Int.mul_ediv_add_emod s (d : ℤ)).symm
      rw [hs, hs_eq, ← zpow_natCast, ← zpow_natCast, ← zpow_mul]
      calc g ^ ((q : ℤ) * ((d : ℤ) * (s / (d : ℤ)) + (r : ℤ)))
          = g ^ (((Fintype.card G : ℕ) : ℤ) * (s / (d : ℤ)) + (q : ℤ) * (r : ℤ)) := by
              congr 1; push_cast [← hmul]; ring
        _ = g ^ (((Fintype.card G : ℕ) : ℤ) * (s / (d : ℤ))) * g ^ ((q : ℤ) * (r : ℤ)) := zpow_add _ _ _
        _ = 1 * g ^ ((q : ℤ) * (r : ℤ)) := by
              rw [zpow_mul, ← hord, zpow_natCast, pow_orderOf_eq_one, one_zpow]
        _ = g ^ ((q : ℤ) * (r : ℤ)) := one_mul _
    · rintro ⟨t, ht⟩
      rw [ht]
      change ((g ^ q) ^ t.1) ^ n = 1
      rw [← pow_mul, ← pow_mul]
      have hdvd : Fintype.card G ∣ q * (t.1 * n) := by
        rw [← hmul]
        rcases Nat.gcd_dvd_left n (Fintype.card G) with ⟨k, hk⟩
        exact ⟨t.1 * k, by rw [hk]; ring⟩
      rw [← hord] at hdvd
      exact orderOf_dvd_iff_pow_eq_one.mp hdvd
  let e : Fin d → (powMonoidHom n : G →* G).ker :=
    fun t => ⟨(g ^ q) ^ t.1, (hker_iff _).mpr ⟨t, rfl⟩⟩
  have hinj : Function.Injective e := by
    intro t1 t2 h
    have heq : (g ^ q) ^ t1.1 = (g ^ q) ^ t2.1 := congr_arg Subtype.val h
    rw [← pow_mul, ← pow_mul] at heq
    have hmod : q * t1.1 ≡ q * t2.1 [MOD orderOf g] := pow_eq_pow_iff_modEq.mp heq
    rw [hord, ← hmul] at hmod
    have hmod2 : t1.1 ≡ t2.1 [MOD d] := by
      have := hmod
      rw [Nat.ModEq] at this ⊢
      have h1 : q * t1.1 % (q * d) = q * (t1.1 % d) := Nat.mul_mod_mul_left q t1.1 d
      have h2 : q * t2.1 % (q * d) = q * (t2.1 % d) := Nat.mul_mod_mul_left q t2.1 d
      rw [mul_comm d q] at this
      rw [h1, h2] at this
      exact mul_left_cancel₀ hq_pos.ne' this
    rw [Nat.ModEq, Nat.mod_eq_of_lt t1.2, Nat.mod_eq_of_lt t2.2] at hmod2
    exact Fin.ext hmod2
  have hsurj : Function.Surjective e := by
    rintro ⟨x, hx⟩
    obtain ⟨t, rfl⟩ := (hker_iff x).mp hx
    exact ⟨t, rfl⟩
  rw [← Nat.card_eq_of_bijective e ⟨hinj, hsurj⟩, Nat.card_fin]

private lemma card_powQuot_eq_gcd (k : Type u) [Field k] [Fintype k] {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (powQuot k n) = Nat.gcd n (Fintype.card k - 1) := by
  classical
  let f : kˣ →* kˣ := powMonoidHom n
  have h1 : Nat.card (kˣ ⧸ f.range) * Nat.card f.range = Nat.card kˣ :=
    (Subgroup.card_eq_card_quotient_mul_card_subgroup f.range).symm
  have h2 : Nat.card f.ker * Nat.card f.range = Nat.card kˣ := by
    have hq := Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv
    rw [← hq, mul_comm]
    exact (Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker).symm
  have hr_pos : 0 < Nat.card f.range := Nat.card_pos
  have heq : Nat.card (kˣ ⧸ f.range) = Nat.card f.ker :=
    mul_right_cancel₀ hr_pos.ne' (h1.trans h2.symm)
  change Nat.card (kˣ ⧸ f.range) = _
  rw [heq, card_ker_pow_eq_gcd hn, Fintype.card_units]

private lemma tame_norm_gen {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) (u : Oˣ) :
    letI : Fact (Irreducible (tamePoly O π n u)) := ⟨tamePoly_irred hπ hn u⟩
    Algebra.norm (FractionRing O) (AdjoinRoot.root (tamePoly O π n u)) =
      algebraMap O (FractionRing O) ((-1 : O) ^ (n + 1) * (u : O) * π) := by
  letI : Fact (Irreducible (tamePoly O π n u)) := ⟨tamePoly_irred hπ hn u⟩
  have hmon : (tamePoly O π n u).Monic := tamePoly_monic π hn u
  have hdeg : (tamePoly O π n u).natDegree = n := tamePoly_natDegree π hn u
  set α : TameExt O π n u := AdjoinRoot.root (tamePoly O π n u)
  have hminK : minpoly (FractionRing O) α = tamePoly O π n u := by
    rw [show α = AdjoinRoot.root (tamePoly O π n u) from rfl,
        AdjoinRoot.minpoly_root hmon.ne_zero, hmon.leadingCoeff, inv_one, map_one, mul_one]
  set F := AlgebraicClosure (FractionRing O)
  have hspl : ((minpoly (FractionRing O) α).map (algebraMap (FractionRing O) F)).Splits :=
    IsAlgClosed.splits _
  have htop : IntermediateField.adjoin (FractionRing O) ({α} : Set (TameExt O π n u)) = ⊤ := by
    have hmem : ∀ q : (FractionRing O)[X],
        aeval α q ∈ IntermediateField.adjoin (FractionRing O) ({α} : Set (TameExt O π n u)) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | monomial k a =>
        rw [aeval_monomial]
        exact mul_mem (IntermediateField.algebraMap_mem _ a)
          (pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton α)) k)
    rw [eq_top_iff]; intro x
    induction x using AdjoinRoot.induction_on with
    | ih p =>
      intro _
      rw [← AdjoinRoot.aeval_eq]
      exact hmem p
  haveI : Module.Finite (FractionRing O) (TameExt O π n u) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis hmon.ne_zero).basis
  have hfin1 : Module.finrank (IntermediateField.adjoin (FractionRing O) ({α} : Set (TameExt O π n u))) (TameExt O π n u) = 1 := by
    rw [htop]
    have hmul := Module.finrank_mul_finrank (FractionRing O)
      (⊤ : IntermediateField (FractionRing O) (TameExt O π n u)) (TameExt O π n u)
    rw [IntermediateField.finrank_top'] at hmul
    have hpos : 0 < Module.finrank (FractionRing O) (TameExt O π n u) := by
      rw [(AdjoinRoot.powerBasis hmon.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hdeg]; omega
    exact mul_left_cancel₀ hpos.ne' (by simpa using hmul)
  apply (algebraMap (FractionRing O) F).injective
  rw [Algebra.norm_eq_prod_roots F hspl, hfin1, pow_one, hminK]
  set pF : F[X] := (tamePoly O π n u).map (algebraMap (FractionRing O) F)
  have hmonF : pF.Monic := hmon.map _
  have hdegF : pF.natDegree = n := by rw [hmon.natDegree_map, hdeg]
  have hsplF : pF.Splits := IsAlgClosed.splits _
  have hfac : pF = (pF.roots.map fun a => X - C a).prod := by
    simpa [hmonF.leadingCoeff] using hsplF.eq_prod_roots
  have hcard : pF.roots.card = n := by
    rw [← hdegF, hsplF.natDegree_eq_card_roots]
  have hev0 := congr_arg (Polynomial.eval 0) hfac
  have hlhs : pF.eval 0 = -(algebraMap (FractionRing O) F (algebraMap O (FractionRing O) ((u : O) * π))) := by
    simp [pF, tamePoly, zero_pow (by omega : n ≠ 0), map_mul]
  have hrhs : (pF.roots.map fun a => X - C a).prod.eval 0 = (-1 : F) ^ n * pF.roots.prod := by
    rw [← hcard]
    have hgen : ∀ s : Multiset F, (s.map fun a => X - C a).prod.eval 0 = (-1 : F) ^ s.card * s.prod := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, eval_sub, eval_X, eval_C,
            zero_sub, ih, Multiset.card_cons, Multiset.prod_cons, pow_succ]
        ring
    exact hgen pF.roots
  rw [hlhs, hrhs] at hev0
  have hprod : pF.roots.prod =
      (-1 : F) ^ (n + 1) * algebraMap (FractionRing O) F (algebraMap O (FractionRing O) ((u : O) * π)) := by
    have hm := congr_arg (fun t => (-1 : F) ^ n * t) hev0
    have hsq : (-1 : F) ^ n * (-1 : F) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    calc pF.roots.prod = (-1 : F) ^ n * ((-1 : F) ^ n * pF.roots.prod) := by rw [← mul_assoc, hsq, one_mul]
      _ = (-1 : F) ^ n * -(algebraMap (FractionRing O) F (algebraMap O (FractionRing O) ((u : O) * π))) := hm.symm
      _ = (-1 : F) ^ (n + 1) * algebraMap (FractionRing O) F (algebraMap O (FractionRing O) ((u : O) * π)) := by
          rw [pow_succ]; ring
  have haroots : (tamePoly O π n u).aroots F = pF.roots := by
    simp [Polynomial.aroots_def, pF]
  rw [haroots, hprod]
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

private lemma tame_adjoin_eq_integralClosure {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n)
    (hnU : IsUnit (n : O)) (u : Oˣ) :
    letI : Fact (Irreducible (tamePoly O π n u)) := ⟨tamePoly_irred hπ hn u⟩
    ∀ z : TameExt O π n u,
      IsIntegral O z ↔ z ∈ Algebra.adjoin O ({AdjoinRoot.root (tamePoly O π n u)} : Set (TameExt O π n u)) := by
  letI : Fact (Irreducible (tamePoly O π n u)) := ⟨tamePoly_irred hπ hn u⟩
  have hmon : (tamePoly O π n u).Monic := tamePoly_monic π hn u
  have hdeg : (tamePoly O π n u).natDegree = n := tamePoly_natDegree π hn u
  let pb : PowerBasis (FractionRing O) (TameExt O π n u) := AdjoinRoot.powerBasis hmon.ne_zero
  have hgen : pb.gen = AdjoinRoot.root (tamePoly O π n u) := rfl
  have hdim : pb.dim = n := by simpa [pb, AdjoinRoot.powerBasis_dim] using hdeg
  have hminK : minpoly (FractionRing O) pb.gen = tamePoly O π n u := by
    rw [hgen, AdjoinRoot.minpoly_root hmon.ne_zero, hmon.leadingCoeff, inv_one, map_one, mul_one]
  have hgen_int : IsIntegral O pb.gen := tame_root_isIntegral π hn u
  have hminO : minpoly O pb.gen = tamePolyO π n u := by
    have hmap : (minpoly O pb.gen).map (algebraMap O (FractionRing O)) =
        (tamePolyO π n u).map (algebraMap O (FractionRing O)) := by
      rw [← minpoly.isIntegrallyClosed_eq_field_fractions' (FractionRing O) hgen_int, hminK, tamePoly_eq_map]
    exact Polynomial.map_injective (algebraMap O (FractionRing O)) (IsFractionRing.injective O _) hmap
  haveI : Algebra.IsSeparable (FractionRing O) (TameExt O π n u) :=
    tame_isSeparable_ext hπ hn hnU u
  haveI : Module.Finite (FractionRing O) (TameExt O π n u) := Module.Finite.of_basis pb.basis
  have hdiscr_val : Algebra.discr (FractionRing O) pb.basis =
      algebraMap O (FractionRing O) ((-1 : O) ^ (n * (n - 1) / 2) * (n : O) ^ n *
        ((-1 : O) ^ (n + 1) * (u : O)) ^ (n - 1) * π ^ (n - 1)) := by
    rw [Algebra.discr_powerBasis_eq_norm, pb.finrank, hdim, hminK]
    have hderiv : (tamePoly O π n u).derivative = C (n : FractionRing O) * X ^ (n - 1) := by
      rw [tamePoly, derivative_sub, derivative_X_pow, derivative_C, sub_zero, C_eq_natCast]
    rw [hderiv, map_mul, map_pow, aeval_C, aeval_X, map_mul, map_pow, Algebra.norm_algebraMap, pb.finrank, hdim]
    have hnorm_gen : Algebra.norm (FractionRing O) pb.gen =
        algebraMap O (FractionRing O) ((-1 : O) ^ (n + 1) * (u : O) * π) :=
      tame_norm_gen hπ hn u
    rw [hnorm_gen]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  let uf : Oˣ :=
    ((-1 : Oˣ) ^ (n * (n - 1) / 2)) * (hnU.unit ^ n) * (((-1 : Oˣ) ^ (n + 1) * u) ^ (n - 1))
  have hdiscr_eq : Algebra.discr (FractionRing O) pb.basis =
      algebraMap O (FractionRing O) ((uf : O) * π ^ (n - 1)) := by
    rw [hdiscr_val]
    congr 1
  intro z
  constructor
  · intro hz
    have hmem := Algebra.discr_mul_isIntegral_mem_adjoin (K := FractionRing O) (L := TameExt O π n u) (R := O) (B := pb) hgen_int hz
    rw [hdiscr_eq, algebraMap_smul, mul_smul] at hmem
    have hsmul : π ^ (n - 1) • z ∈ Algebra.adjoin O ({pb.gen} : Set (TameExt O π n u)) := by
      have h1 := Subalgebra.smul_mem (Algebra.adjoin O ({pb.gen} : Set (TameExt O π n u))) hmem (↑uf⁻¹ : O)
      rw [← mul_smul, show (↑uf⁻¹ : O) * (uf : O) = 1 from uf.inv_mul, one_smul] at h1
      exact h1
    have hei : (minpoly O pb.gen).IsEisensteinAt (Ideal.span {π}) := by
      rw [hminO]; exact tamePolyO_isEisenstein hπ hn u
    exact mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt hπ.prime hgen_int hz hsmul hei
  · intro hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact hgen_int
    | algebraMap r => exact isIntegral_algebraMap
    | add x y _ _ hx hy => exact hx.add hy
    | mul x y _ _ hx hy => exact hx.mul hy

private lemma tame_pb_and_discr {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n)
    (hnU : IsUnit (n : O)) (u : Oˣ) :
    letI : Fact (Irreducible (tamePoly O π n u)) := ⟨tamePoly_irred hπ hn u⟩
    ∃ (b : Module.Basis (Fin n) O (integralClosure O (TameExt O π n u))),
      Associated (Algebra.discr O b) (π ^ (n - 1)) := by
  letI : Fact (Irreducible (tamePoly O π n u)) := ⟨tamePoly_irred hπ hn u⟩
  have hmon : (tamePoly O π n u).Monic := tamePoly_monic π hn u
  have hmonO : (tamePolyO π n u).Monic := tamePolyO_monic π hn u
  have hdeg : (tamePoly O π n u).natDegree = n := tamePoly_natDegree π hn u
  let pb : PowerBasis (FractionRing O) (TameExt O π n u) := AdjoinRoot.powerBasis hmon.ne_zero
  have hgen : pb.gen = AdjoinRoot.root (tamePoly O π n u) := rfl
  have hdim : pb.dim = n := by simpa [pb, AdjoinRoot.powerBasis_dim] using hdeg
  have hminK : minpoly (FractionRing O) pb.gen = tamePoly O π n u := by
    rw [hgen, AdjoinRoot.minpoly_root hmon.ne_zero, hmon.leadingCoeff, inv_one, map_one, mul_one]
  have hgen_int : IsIntegral O pb.gen := tame_root_isIntegral π hn u
  have hminO : minpoly O pb.gen = tamePolyO π n u := by
    have hmap : (minpoly O pb.gen).map (algebraMap O (FractionRing O)) =
        (tamePolyO π n u).map (algebraMap O (FractionRing O)) := by
      rw [← minpoly.isIntegrallyClosed_eq_field_fractions' (FractionRing O) hgen_int, hminK, tamePoly_eq_map]
    exact Polynomial.map_injective (algebraMap O (FractionRing O)) (IsFractionRing.injective O _) hmap
  haveI : Algebra.IsSeparable (FractionRing O) (TameExt O π n u) :=
    tame_isSeparable_ext hπ hn hnU u
  haveI : Module.Finite (FractionRing O) (TameExt O π n u) := Module.Finite.of_basis pb.basis
  have hdiscr_val : Algebra.discr (FractionRing O) pb.basis =
      algebraMap O (FractionRing O) ((-1 : O) ^ (n * (n - 1) / 2) * (n : O) ^ n *
        ((-1 : O) ^ (n + 1) * (u : O)) ^ (n - 1) * π ^ (n - 1)) := by
    rw [Algebra.discr_powerBasis_eq_norm, pb.finrank, hdim, hminK]
    have hderiv : (tamePoly O π n u).derivative = C (n : FractionRing O) * X ^ (n - 1) := by
      rw [tamePoly, derivative_sub, derivative_X_pow, derivative_C, sub_zero, C_eq_natCast]
    rw [hderiv, map_mul, map_pow, aeval_C, aeval_X, map_mul, map_pow, Algebra.norm_algebraMap, pb.finrank, hdim]
    have hnorm_gen : Algebra.norm (FractionRing O) pb.gen =
        algebraMap O (FractionRing O) ((-1 : O) ^ (n + 1) * (u : O) * π) :=
      tame_norm_gen hπ hn u
    rw [hnorm_gen]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  let uf : Oˣ :=
    ((-1 : Oˣ) ^ (n * (n - 1) / 2)) * (hnU.unit ^ n) * (((-1 : Oˣ) ^ (n + 1) * u) ^ (n - 1))
  have hdiscr_eq : Algebra.discr (FractionRing O) pb.basis =
      algebraMap O (FractionRing O) ((uf : O) * π ^ (n - 1)) := by
    rw [hdiscr_val]; congr 1
  have heq_sub := tame_adjoin_eq_integralClosure hπ hn hnU u
  let pbF : Module.Basis (Fin n) (FractionRing O) (TameExt O π n u) :=
    pb.basis.reindex (finCongr hdim)
  have hpbF_apply : ∀ i : Fin n, pbF i = pb.gen ^ i.1 := by
    intro i; simp [pbF, PowerBasis.coe_basis]
  let bv : Fin n → integralClosure O (TameExt O π n u) := fun i =>
    ⟨pb.gen ^ i.1, (heq_sub _).mpr (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) _)⟩
  have hli : LinearIndependent O bv := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval : ∑ i : Fin n, algebraMap O (FractionRing O) (c i) • pbF i = 0 := by
      have hv := congr_arg Subtype.val hc
      have hv' : ∑ i : Fin n, c i • pb.gen ^ i.1 = 0 := by
        simpa [bv] using hv
      simpa only [algebraMap_smul, hpbF_apply] using hv'
    have hcF := Fintype.linearIndependent_iff.mp pbF.linearIndependent
      (fun i => algebraMap O (FractionRing O) (c i)) hval
    intro i
    exact IsFractionRing.injective O (FractionRing O) (by simpa using hcF i)
  have hspan : ⊤ ≤ Submodule.span O (Set.range bv) := by
    rintro ⟨z, hz⟩ _
    have hmem := (heq_sub z).mp hz
    have hpoly : ∀ p : O[X], ∃ c : Fin n → O, ∑ i : Fin n, c i • pb.gen ^ i.1 = aeval pb.gen p := by
      intro p
      let r := p %ₘ (tamePolyO π n u)
      have haev : aeval pb.gen r = aeval pb.gen p := by
        have hdiv := modByMonic_add_div p (tamePolyO π n u)
        have hp0 : aeval pb.gen (tamePolyO π n u) = 0 := by rw [← hminO]; exact minpoly.aeval O pb.gen
        have h := congr_arg (aeval pb.gen) hdiv
        simp only [map_add, map_mul, hp0, zero_mul, add_zero] at h
        exact h
      refine ⟨fun i => r.coeff i.1, ?_⟩
      by_cases hr0 : r = 0
      · simp [hr0, ← haev]
      · have hdeg_r : r.natDegree < n := by
          have hlt := degree_modByMonic_lt p hmonO
          rw [degree_eq_natDegree hr0, degree_eq_natDegree hmonO.ne_zero,
              tamePolyO_natDegree π hn u] at hlt
          exact_mod_cast hlt
        rw [← haev, aeval_eq_sum_range' hdeg_r,
            Fin.sum_univ_eq_sum_range (fun i => r.coeff i • pb.gen ^ i)]
    obtain ⟨p, hp⟩ := (Algebra.adjoin_singleton_eq_range_aeval O pb.gen).le hmem
    obtain ⟨c, hc⟩ := hpoly p
    have : (⟨z, hz⟩ : integralClosure O (TameExt O π n u)) = ∑ i : Fin n, c i • bv i :=
      Subtype.ext (by
        have h1 : aeval pb.gen p = z := hp
        simpa [bv, h1] using hc.symm)
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b : Module.Basis (Fin n) O (integralClosure O (TameExt O π n u)) := Module.Basis.mk hli hspan
  have hdiscr_b : algebraMap O (FractionRing O) (Algebra.discr O b) = Algebra.discr (FractionRing O) pbF := by
    rw [Algebra.discr_def, Algebra.discr_def, RingHom.map_det]
    congr 1; apply Matrix.ext; intro i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply]
    have hmat : ∀ x : integralClosure O (TameExt O π n u),
        algebraMap O (FractionRing O) (Algebra.trace O _ x) = Algebra.trace (FractionRing O) _ x.1 := by
      intro x
      rw [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace pbF]
      simp only [Matrix.trace, Matrix.diag, map_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Algebra.leftMulMatrix_eq_repr_mul]
      have hsum : x.1 * pbF p = ∑ r : Fin n, algebraMap O (FractionRing O) (b.repr (x * b p) r) • pbF r := by
        have hv := congr_arg Subtype.val (b.sum_repr (x * b p))
        simpa only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, algebraMap_smul,
          b, Module.Basis.mk_apply, bv, hpbF_apply, Subalgebra.coe_mul] using hv.symm
      have := congr_arg (fun y => pbF.repr y p) hsum
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at this
      exact this.symm
    have hij := hmat (b i * b j)
    simpa [b, Module.Basis.mk_apply, bv, hpbF_apply, Subalgebra.coe_mul] using hij
  have hdiscr_reindex : Algebra.discr (FractionRing O) pbF = Algebra.discr (FractionRing O) pb.basis := by
    have hpbF_eq : (pbF : Fin n → TameExt O π n u) = ⇑pb.basis ∘ ⇑(finCongr hdim).symm :=
      funext fun i => by simp [pbF]
    rw [hpbF_eq]
    exact Algebra.discr_reindex (FractionRing O) pb.basis (finCongr hdim)
  refine ⟨b, ?_⟩
  have heqO : Algebra.discr O b = (uf : O) * π ^ (n - 1) :=
    IsFractionRing.injective O (FractionRing O) ((hdiscr_b.trans hdiscr_reindex).trans hdiscr_eq)
  rw [heqO]
  exact ⟨uf⁻¹, by rw [mul_comm (uf : O), mul_assoc, Units.mul_inv, mul_one]⟩

private lemma tame_res_and_roots {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n)
    (hnU : IsUnit (n : O)) (u : Oˣ) :
    letI : Fact (Irreducible (tamePoly O π n u)) := ⟨tamePoly_irred hπ hn u⟩
    ∃ (resK : integralClosure O (TameExt O π n u) →+* IsLocalRing.ResidueField O),
      (∀ a : O, resK (algebraMap O _ a) = IsLocalRing.residue O a) ∧
      (∀ x : integralClosure O (TameExt O π n u), IsUnit x ↔ resK x ≠ 0) := by
  letI : Fact (Irreducible (tamePoly O π n u)) := ⟨tamePoly_irred hπ hn u⟩
  have hmonO : (tamePolyO π n u).Monic := tamePolyO_monic π hn u
  let α : TameExt O π n u := AdjoinRoot.root (tamePoly O π n u)
  have hα_int : IsIntegral O α := tame_root_isIntegral π hn u
  let αO : integralClosure O (TameExt O π n u) := ⟨α, hα_int⟩
  have hαO_pow : αO ^ n = algebraMap O _ ((u : O) * π) := Subtype.ext (tame_root_pow π n u)
  have heq_sub := tame_adjoin_eq_integralClosure hπ hn hnU u
  obtain ⟨bO, _⟩ := tame_pb_and_discr hπ hn hnU u
  haveI hfin : Module.Finite O (integralClosure O (TameExt O π n u)) := Module.Finite.of_basis bO
  let AR := AdjoinRoot (tamePolyO π n u)
  let φ : AR →+* integralClosure O (TameExt O π n u) :=
    AdjoinRoot.lift (algebraMap O _) αO (by
      have h : aeval αO (tamePolyO π n u) = 0 := by
        simp only [tamePolyO, map_sub, map_pow, aeval_X, aeval_C]
        exact sub_eq_zero.mpr hαO_pow
      simpa [aeval_def] using h)
  have hφ_mk : ∀ p : O[X], φ (AdjoinRoot.mk (tamePolyO π n u) p) = p.eval₂ (algebraMap O _) αO :=
    fun p => AdjoinRoot.lift_mk (i := algebraMap O _) (a := αO) _ p
  have hφ_mk_val : ∀ p : O[X], (φ (AdjoinRoot.mk (tamePolyO π n u) p)).1 = aeval α p := by
    intro p
    rw [hφ_mk p]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [eval₂_add, map_add, hp, hq]
    | monomial k a => simp [eval₂_monomial, aeval_monomial, αO]
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨z, hz⟩
    obtain ⟨p, hp⟩ := (Algebra.adjoin_singleton_eq_range_aeval O α).le ((heq_sub z).mp hz)
    refine ⟨AdjoinRoot.mk (tamePolyO π n u) p, Subtype.ext ?_⟩
    rw [hφ_mk_val]
    exact hp
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    have hx : φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    refine sub_eq_zero.mp ?_
    set d := x - y
    revert hx
    induction d using AdjoinRoot.induction_on with
    | ih p =>
      intro hx
      have hp0 : aeval α p = 0 := by
        have hv := congr_arg Subtype.val hx
        rwa [hφ_mk_val] at hv
      have hpF : aeval α (p.map (algebraMap O (FractionRing O))) = 0 := by
        rwa [Polynomial.aeval_map_algebraMap]
      have hdvdF : tamePoly O π n u ∣ p.map (algebraMap O (FractionRing O)) := by
        rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
        exact hpF
      rw [tamePoly_eq_map] at hdvdF
      have hremF : (p.map (algebraMap O (FractionRing O))) %ₘ
          ((tamePolyO π n u).map (algebraMap O (FractionRing O))) = 0 := by
        rcases hdvdF with ⟨q, hq⟩
        have huniq := div_modByMonic_unique q 0 (hmonO.map _) ⟨by rw [zero_add, ← hq], by
          rw [degree_zero]
          exact bot_lt_iff_ne_bot.mpr (by
            rw [degree_eq_natDegree (hmonO.map _).ne_zero]; exact WithBot.coe_ne_bot)⟩
        exact huniq.2
      have hrem : p %ₘ tamePolyO π n u = 0 := by
        have hm := Polynomial.map_modByMonic (algebraMap O (FractionRing O)) hmonO (p := p)
        rw [hremF] at hm
        exact Polynomial.map_injective _ (IsFractionRing.injective O _) (by simpa using hm)
      have hdvdO : tamePolyO π n u ∣ p := by
        refine ⟨p /ₘ tamePolyO π n u, ?_⟩
        have h := modByMonic_add_div p (tamePolyO π n u)
        rw [hrem, zero_add] at h
        exact h.symm
      exact AdjoinRoot.mk_eq_zero.mpr hdvdO
  let e : AR ≃+* integralClosure O (TameExt O π n u) := RingEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  let resAR : AR →+* IsLocalRing.ResidueField O :=
    AdjoinRoot.lift (IsLocalRing.residue O) 0 (by
      simp only [tamePolyO, eval₂_sub, eval₂_X_pow, eval₂_C, zero_pow (by omega : n ≠ 0),
        zero_sub, neg_eq_zero]
      rw [map_mul]
      have hπ0 : IsLocalRing.residue O π = 0 :=
        (IsLocalRing.residue_eq_zero_iff π).mpr
          ((IsLocalRing.mem_maximalIdeal π).mpr (mem_nonunits_iff.mpr hπ.not_isUnit))
      rw [hπ0, mul_zero])
  let resK : integralClosure O (TameExt O π n u) →+* IsLocalRing.ResidueField O :=
    resAR.comp e.symm.toRingHom
  have hresO : ∀ a : O, resK (algebraMap O _ a) = IsLocalRing.residue O a := by
    intro a
    have he_a : e (AdjoinRoot.of (tamePolyO π n u) a) = algebraMap O _ a := by
      change φ (AdjoinRoot.of (tamePolyO π n u) a) = algebraMap O _ a
      exact AdjoinRoot.lift_of _
    change resAR (e.symm (algebraMap O _ a)) = IsLocalRing.residue O a
    rw [← he_a, e.symm_apply_apply]
    exact AdjoinRoot.lift_of _
  refine ⟨resK, hresO, ?_⟩
  intro x
  constructor
  · intro hux h0
    exact (hux.map resK).ne_zero h0
  · intro hne
    have hnot_mem : ∀ (M : Ideal (integralClosure O (TameExt O π n u))), M.IsMaximal → x ∉ M := by
      intro M hM hxM
      haveI : M.IsPrime := hM.isPrime
      have hπ_in : algebraMap O _ π ∈ M := by
        haveI : (M.comap (algebraMap O (integralClosure O (TameExt O π n u)))).IsMaximal :=
          Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M
        have hcomap_eq : M.comap (algebraMap O (integralClosure O (TameExt O π n u))) =
            IsLocalRing.maximalIdeal O :=
          IsLocalRing.eq_maximalIdeal ‹_›
        have hπm : π ∈ IsLocalRing.maximalIdeal O :=
          (IsLocalRing.mem_maximalIdeal π).mpr (mem_nonunits_iff.mpr hπ.not_isUnit)
        rwa [← hcomap_eq] at hπm
      have hα_in : αO ∈ M := by
        have : αO ^ n ∈ M := by
          rw [hαO_pow, map_mul]
          exact M.mul_mem_left _ hπ_in
        exact hM.isPrime.mem_of_pow_mem n this
      have hp_ex : ∃ p : O[X], e (AdjoinRoot.mk (tamePolyO π n u) p) = x := by
        obtain ⟨y, hy⟩ := e.surjective x
        induction y using AdjoinRoot.induction_on with
        | ih p => exact ⟨p, hy⟩
      rcases hp_ex with ⟨p, hp⟩
      have hres_p : IsLocalRing.residue O (p.coeff 0) = resK x := by
        have h1 : resK x = resAR (AdjoinRoot.mk (tamePolyO π n u) p) := by
          rw [← hp]; change resAR (e.symm (e _)) = _; rw [e.symm_apply_apply]
        rw [h1, AdjoinRoot.lift_mk]
        have hp0 : p = C (p.coeff 0) + X * p.divX := by
          simpa [add_comm] using (Polynomial.X_mul_divX_add p).symm
        conv_rhs => rw [hp0]
        simp [eval₂_add, eval₂_C, eval₂_mul, eval₂_X]
      have ha0_u : IsUnit (p.coeff 0) := by
        by_contra hnu
        have h0 : IsLocalRing.residue O (p.coeff 0) = 0 :=
          (IsLocalRing.residue_eq_zero_iff _).mpr
            ((IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hnu))
        exact hne (hres_p.symm.trans h0)
      have hx_eq : x = algebraMap O _ (p.coeff 0) + αO * e (AdjoinRoot.mk (tamePolyO π n u) p.divX) := by
        rw [← hp]
        have hp0 : p = C (p.coeff 0) + X * p.divX := by
          simpa [add_comm] using (Polynomial.X_mul_divX_add p).symm
        conv_lhs => rw [hp0]
        change φ (AdjoinRoot.mk _ (C (p.coeff 0) + X * p.divX)) = _
        rw [hφ_mk, eval₂_add, eval₂_C, eval₂_mul, eval₂_X, ← hφ_mk]
        rfl
      have ha0_in : algebraMap O _ (p.coeff 0) ∈ M := by
        have h1 := M.sub_mem hxM (M.mul_mem_right (e (AdjoinRoot.mk (tamePolyO π n u) p.divX)) hα_in)
        rw [hx_eq, add_sub_cancel_right] at h1
        exact h1
      exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M ha0_in (ha0_u.map _))
    by_contra hnu
    have hne_top : Ideal.span {x} ≠ ⊤ := fun htop => hnu (Ideal.span_singleton_eq_top.mp htop)
    obtain ⟨M, hM, hxM⟩ := Ideal.exists_le_maximal (Ideal.span {x}) hne_top
    exact hnot_mem M hM (hxM (Ideal.mem_span_singleton_self x))

private lemma tame_algEquiv_iff {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n)
    (hnU : IsUnit (n : O)) (u v : Oˣ) :
    Nonempty (TameExt O π n u ≃ₐ[FractionRing O] TameExt O π n v) ↔
      residueUnitsHom O u * (residueUnitsHom O v)⁻¹ ∈ powSubgroup (IsLocalRing.ResidueField O) n := by
  letI : Fact (Irreducible (tamePoly O π n u)) := ⟨tamePoly_irred hπ hn u⟩
  letI : Fact (Irreducible (tamePoly O π n v)) := ⟨tamePoly_irred hπ hn v⟩
  let αu : TameExt O π n u := AdjoinRoot.root (tamePoly O π n u)
  let αv : TameExt O π n v := AdjoinRoot.root (tamePoly O π n v)
  have hαu_pow : αu ^ n = algebraMap O (TameExt O π n u) ((u : O) * π) := tame_root_pow π n u
  have hαv_pow : αv ^ n = algebraMap O (TameExt O π n v) ((v : O) * π) := tame_root_pow π n v
  have hmapO_inj : Function.Injective (algebraMap O (TameExt O π n v)) := by
    intro a b hab
    rw [IsScalarTower.algebraMap_apply O (FractionRing O) (TameExt O π n v),
        IsScalarTower.algebraMap_apply O (FractionRing O) (TameExt O π n v)] at hab
    exact IsFractionRing.injective O (FractionRing O)
      ((algebraMap (FractionRing O) (TameExt O π n v)).injective hab)
  have hαv_ne : αv ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : n ≠ 0)] at hαv_pow
    have h0' : (v : O) * π = 0 := hmapO_inj (by rw [map_zero]; exact hαv_pow.symm)
    exact mul_ne_zero v.ne_zero hπ.ne_zero h0'
  constructor
  · rintro ⟨φ⟩
    let γ : TameExt O π n v := φ αu * αv⁻¹
    have hγ_pow : γ ^ n = algebraMap O (TameExt O π n v) ((u * v⁻¹ : Oˣ) : O) := by
      have hφ_pow : (φ αu) ^ n = algebraMap O (TameExt O π n v) ((u : O) * π) := by
        rw [← map_pow, hαu_pow, IsScalarTower.algebraMap_apply O (FractionRing O) (TameExt O π n u),
            AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply O (FractionRing O) (TameExt O π n v)]
      have hvp_ne : algebraMap O (TameExt O π n v) ((v : O) * π) ≠ 0 := fun h0 =>
        mul_ne_zero v.ne_zero hπ.ne_zero (hmapO_inj (by rwa [map_zero]))
      rw [show γ = φ αu * αv⁻¹ from rfl, mul_pow, inv_pow, hφ_pow, hαv_pow]
      rw [show (u : O) * π = ((u * v⁻¹ : Oˣ) : O) * ((v : O) * π) from by
        simp [mul_assoc, mul_left_comm, mul_comm]]
      rw [map_mul, mul_assoc, mul_inv_cancel₀ hvp_ne, mul_one]
    have hγ_int : IsIntegral O γ :=
      ⟨X ^ n - C ((u * v⁻¹ : Oˣ) : O),
        monic_X_pow_sub (lt_of_le_of_lt degree_C_le (by exact_mod_cast (by omega : 0 < n))),
        by simp [hγ_pow]⟩
    have hγinv_int : IsIntegral O γ⁻¹ :=
      ⟨X ^ n - C ((v * u⁻¹ : Oˣ) : O),
        monic_X_pow_sub (lt_of_le_of_lt degree_C_le (by exact_mod_cast (by omega : 0 < n))),
        by
          have hinv_pow : (γ⁻¹) ^ n = algebraMap O (TameExt O π n v) ((v * u⁻¹ : Oˣ) : O) := by
            rw [inv_pow, hγ_pow]
            have : algebraMap O (TameExt O π n v) ((u * v⁻¹ : Oˣ) : O) *
                   algebraMap O (TameExt O π n v) ((v * u⁻¹ : Oˣ) : O) = 1 := by
              rw [← map_mul, show ((u * v⁻¹ : Oˣ) : O) * ((v * u⁻¹ : Oˣ) : O) = 1 from by
                rw [← Units.val_mul, show (u * v⁻¹) * (v * u⁻¹) = (1 : Oˣ) from by group, Units.val_one],
                map_one]
            exact inv_eq_of_mul_eq_one_right this
          simp [hinv_pow]⟩
    obtain ⟨resK, hresO, _⟩ := tame_res_and_roots hπ hn hnU v
    let γO : integralClosure O (TameExt O π n v) := ⟨γ, hγ_int⟩
    have hγ_ne : γ ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega : n ≠ 0)] at hγ_pow
      exact (u * v⁻¹).ne_zero (hmapO_inj (by rw [map_zero]; exact hγ_pow.symm))
    have hγ_u : IsUnit γO := ⟨⟨γO, ⟨γ⁻¹, hγinv_int⟩,
      Subtype.ext (mul_inv_cancel₀ hγ_ne),
      Subtype.ext (inv_mul_cancel₀ hγ_ne)⟩, rfl⟩
    let w : (IsLocalRing.ResidueField O)ˣ := (hγ_u.map resK).unit
    refine ⟨w, Units.ext ?_⟩
    change (resK γO) ^ n = IsLocalRing.residue O ((u * v⁻¹ : Oˣ) : O)
    rw [← map_pow, show γO ^ n = algebraMap O _ ((u * v⁻¹ : Oˣ) : O) from Subtype.ext hγ_pow, hresO]
  · rintro ⟨w, hw⟩
    have hres_eq : (w : IsLocalRing.ResidueField O) ^ n = IsLocalRing.residue O ((u * v⁻¹ : Oˣ) : O) := by
      have := congr_arg Units.val hw
      simpa [residueUnitsHom] using this
    obtain ⟨c, ⟨hcn, _⟩, _⟩ := exists_unique_nth_root_of_res hn hnU (u * v⁻¹).isUnit hres_eq
    have hmk_uv : ∀ (w1 : TameExt O π n v), w1 ^ n = algebraMap O _ ((u : O) * π) →
        Nonempty (TameExt O π n u ≃ₐ[FractionRing O] TameExt O π n v) := by
      intro w1 hw1
      let f1 : TameExt O π n u →ₐ[FractionRing O] TameExt O π n v :=
        AdjoinRoot.liftAlgHom (tamePoly O π n u) (Algebra.ofId (FractionRing O) (TameExt O π n v)) w1 (by
          simp only [tamePoly, eval₂_sub, eval₂_X_pow, eval₂_C]
          have hw1' : w1 ^ n = (Algebra.ofId (FractionRing O) (TameExt O π n v))
              (algebraMap O (FractionRing O) ((u : O) * π)) := by
            rw [Algebra.ofId_apply, ← IsScalarTower.algebraMap_apply O (FractionRing O)]
            exact hw1
          exact sub_eq_zero.mpr hw1')
      haveI : Module.Finite (FractionRing O) (TameExt O π n u) :=
        Module.Finite.of_basis (AdjoinRoot.powerBasis (tamePoly_monic π hn u).ne_zero).basis
      haveI : Module.Finite (FractionRing O) (TameExt O π n v) :=
        Module.Finite.of_basis (AdjoinRoot.powerBasis (tamePoly_monic π hn v).ne_zero).basis
      have hdim_eq : Module.finrank (FractionRing O) (TameExt O π n u) =
          Module.finrank (FractionRing O) (TameExt O π n v) := by
        rw [(AdjoinRoot.powerBasis (tamePoly_monic π hn u).ne_zero).finrank,
            (AdjoinRoot.powerBasis (tamePoly_monic π hn v).ne_zero).finrank,
            AdjoinRoot.powerBasis_dim, AdjoinRoot.powerBasis_dim,
            tamePoly_natDegree π hn u, tamePoly_natDegree π hn v]
      have hbij : Function.Bijective f1 :=
        ⟨f1.toRingHom.injective,
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f1.toLinearMap) hdim_eq).mp f1.toRingHom.injective⟩
      exact ⟨AlgEquiv.ofBijective f1 hbij⟩
    refine hmk_uv (algebraMap O _ c * αv) ?_
    rw [mul_pow, ← map_pow, hcn, hαv_pow, ← map_mul]
    congr 1
    simp [mul_assoc, mul_left_comm, mul_comm]

private lemma tame_card_aut_eq_gcd [Fintype (IsLocalRing.ResidueField O)]
    {π : O} (hπ : Irreducible π) {n : ℕ} (hn : 1 ≤ n) (hnU : IsUnit (n : O)) (u : Oˣ) :
    letI : Fact (Irreducible (tamePoly O π n u)) := ⟨tamePoly_irred hπ hn u⟩
    Nat.card (TameExt O π n u ≃ₐ[FractionRing O] TameExt O π n u) =
      Nat.gcd n (Fintype.card (IsLocalRing.ResidueField O) - 1) := by
  letI : Fact (Irreducible (tamePoly O π n u)) := ⟨tamePoly_irred hπ hn u⟩
  let α : TameExt O π n u := AdjoinRoot.root (tamePoly O π n u)
  have hα_pow : α ^ n = algebraMap O (TameExt O π n u) ((u : O) * π) := tame_root_pow π n u
  have hmapO_inj : Function.Injective (algebraMap O (TameExt O π n u)) := by
    intro a b hab
    rw [IsScalarTower.algebraMap_apply O (FractionRing O) (TameExt O π n u),
        IsScalarTower.algebraMap_apply O (FractionRing O) (TameExt O π n u)] at hab
    exact IsFractionRing.injective O (FractionRing O)
      ((algebraMap (FractionRing O) (TameExt O π n u)).injective hab)
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : n ≠ 0)] at hα_pow
    exact mul_ne_zero u.ne_zero hπ.ne_zero (hmapO_inj (by rw [map_zero]; exact hα_pow.symm))
  let kerN := (powMonoidHom n : (IsLocalRing.ResidueField O)ˣ →* (IsLocalRing.ResidueField O)ˣ).ker
  obtain ⟨resK, hresO, hunit_iff⟩ := tame_res_and_roots hπ hn hnU u
  have hζ_eq : ∀ ζ : kerN, (ζ.1 : IsLocalRing.ResidueField O) ^ n = IsLocalRing.residue O 1 := by
    intro ζ
    have : ζ.1 ^ n = 1 := ζ.2
    rw [← Units.val_pow_eq_pow_val, this, Units.val_one, map_one]
  let liftOf : kerN → O := fun ζ =>
    (exists_unique_nth_root_of_res hn hnU isUnit_one (hζ_eq ζ)).choose
  have hlift_spec : ∀ ζ : kerN, liftOf ζ ^ n = 1 ∧ IsLocalRing.residue O (liftOf ζ) = (ζ.1 : IsLocalRing.ResidueField O) :=
    fun ζ => (exists_unique_nth_root_of_res hn hnU isUnit_one (hζ_eq ζ)).choose_spec.1
  have hroot_eval : ∀ ζ : kerN, (tamePoly O π n u).eval₂
      (Algebra.ofId (FractionRing O) (TameExt O π n u)).toRingHom
      (algebraMap O (TameExt O π n u) (liftOf ζ) * α) = 0 := by
    intro ζ
    simp only [tamePoly, eval₂_sub, eval₂_X_pow, eval₂_C]
    have h1 : (algebraMap O (TameExt O π n u) (liftOf ζ) * α) ^ n =
        (Algebra.ofId (FractionRing O) (TameExt O π n u))
          (algebraMap O (FractionRing O) ((u : O) * π)) := by
      rw [mul_pow, ← map_pow, (hlift_spec ζ).1, map_one, one_mul, hα_pow,
          Algebra.ofId_apply, ← IsScalarTower.algebraMap_apply O (FractionRing O)]
    exact sub_eq_zero.mpr h1
  let toAut : kerN → (TameExt O π n u ≃ₐ[FractionRing O] TameExt O π n u) := fun ζ =>
    let f : TameExt O π n u →ₐ[FractionRing O] TameExt O π n u :=
      AdjoinRoot.liftAlgHom (tamePoly O π n u) (Algebra.ofId (FractionRing O) (TameExt O π n u))
        (algebraMap O _ (liftOf ζ) * α) (hroot_eval ζ)
    haveI : Module.Finite (FractionRing O) (TameExt O π n u) :=
      Module.Finite.of_basis (AdjoinRoot.powerBasis (tamePoly_monic π hn u).ne_zero).basis
    AlgEquiv.ofBijective f ⟨f.toRingHom.injective,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) rfl).mp f.toRingHom.injective⟩
  have htoAut_α : ∀ ζ : kerN, toAut ζ α = algebraMap O _ (liftOf ζ) * α := by
    intro ζ
    change (AdjoinRoot.lift (Algebra.ofId (FractionRing O) (TameExt O π n u)).toRingHom
      (algebraMap O (TameExt O π n u) (liftOf ζ) * α) (hroot_eval ζ)) (AdjoinRoot.root (tamePoly O π n u)) = _
    exact AdjoinRoot.lift_root (hroot_eval ζ)
  have hinj : Function.Injective toAut := by
    intro ζ1 ζ2 h
    have h1 := congr_arg (fun σ => σ α) h
    rw [htoAut_α, htoAut_α] at h1
    have h3 : liftOf ζ1 = liftOf ζ2 := hmapO_inj (mul_right_cancel₀ hα_ne h1)
    apply Subtype.ext; apply Units.ext
    rw [← (hlift_spec ζ1).2, ← (hlift_spec ζ2).2, h3]
  have hsurj : Function.Surjective toAut := by
    intro σ
    let γ : TameExt O π n u := σ α * α⁻¹
    have hγ_pow : γ ^ n = 1 := by
      have hσ_pow : (σ α) ^ n = α ^ n := by
        rw [← map_pow, hα_pow, IsScalarTower.algebraMap_apply O (FractionRing O), AlgEquiv.commutes]
      rw [show γ = σ α * α⁻¹ from rfl, mul_pow, inv_pow, hσ_pow, mul_inv_cancel₀ (pow_ne_zero n hα_ne)]
    have hγ_int : IsIntegral O γ := ⟨X ^ n - 1,
      monic_X_pow_sub (by rw [degree_one]; exact_mod_cast (by omega : 0 < n)), by simp [hγ_pow]⟩
    let γO : integralClosure O (TameExt O π n u) := ⟨γ, hγ_int⟩
    have hres_pow : (resK γO) ^ n = 1 := by
      rw [← map_pow, show γO ^ n = 1 from Subtype.ext hγ_pow, map_one]
    have hres_ne : resK γO ≠ 0 := fun h0 => by
      rw [h0, zero_pow (by omega : n ≠ 0)] at hres_pow; exact zero_ne_one hres_pow
    let ζ0 : (IsLocalRing.ResidueField O)ˣ := Units.mk0 (resK γO) hres_ne
    have hζ0_mem : ζ0 ∈ kerN := Units.ext (by simpa [ζ0] using hres_pow)
    let ζ : kerN := ⟨ζ0, hζ0_mem⟩
    have hγ_eq : γ = algebraMap O _ (liftOf ζ) := by
      haveI : IsLocalRing (integralClosure O (TameExt O π n u)) :=
        IsLocalRing.of_nonunits_add (by
          intro a b ha hb
          have ha0 : resK a = 0 := by by_contra h; exact ha ((hunit_iff a).mpr h)
          have hb0 : resK b = 0 := by by_contra h; exact hb ((hunit_iff b).mpr h)
          rw [mem_nonunits_iff]
          intro hu; exact (hu.map resK).ne_zero (by rw [map_add, ha0, hb0, add_zero]))
      let lO : integralClosure O (TameExt O π n u) := algebraMap O _ (liftOf ζ)
      let fO : (integralClosure O (TameExt O π n u))[X] := X ^ n - 1
      have hlO_root : fO.eval lO = 0 := by simp [fO, lO, ← map_pow, (hlift_spec ζ).1]
      have hγO_root : fO.eval γO = 0 := by simp [fO, show γO ^ n = 1 from Subtype.ext hγ_pow]
      have hsub_nu : ¬ IsUnit (lO - γO) := by
        intro hu
        apply (hu.map resK).ne_zero
        rw [map_sub, hresO _, (hlift_spec ζ).2]
        simp [ζ, ζ0]
      have hlO_u : IsUnit (liftOf ζ) := by
        by_contra hnu
        have hm : liftOf ζ ^ n ∈ IsLocalRing.maximalIdeal O :=
          Ideal.pow_mem_of_mem _ ((IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hnu)) n (by omega)
        rw [(hlift_spec ζ).1] at hm
        exact IsLocalRing.maximalIdeal.isMaximal O |>.ne_top (Ideal.eq_top_of_isUnit_mem _ hm isUnit_one)
      have hderiv_u : IsUnit (fO.derivative.eval lO) := by
        simp only [fO, derivative_sub, derivative_X_pow, derivative_one, sub_zero, eval_mul,
          eval_C, eval_pow, eval_X]
        rw [show (n : integralClosure O (TameExt O π n u)) = algebraMap O _ (n : O) from (map_natCast _ _).symm]
        exact (hnU.map _).mul ((hlO_u.map _).pow _)
      have heq_O : lO = γO := IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub hlO_root hγO_root hsub_nu hderiv_u
      exact (congr_arg Subtype.val heq_O).symm
    refine ⟨ζ, ?_⟩
    apply AlgEquiv.ext
    intro x
    change (toAut ζ).toAlgHom x = σ.toAlgHom x
    have hhom : (toAut ζ).toAlgHom = σ.toAlgHom := by
      apply AdjoinRoot.algHom_ext
      change toAut ζ α = σ α
      rw [htoAut_α, ← hγ_eq, show γ = σ α * α⁻¹ from rfl, mul_assoc, inv_mul_cancel₀ hα_ne, mul_one]
    exact congr_fun (congr_arg DFunLike.coe hhom) x
  rw [← Nat.card_eq_of_bijective toAut ⟨hinj, hsurj⟩]
  classical
  rw [card_ker_pow_eq_gcd hn, Fintype.card_units]

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_428437.main := by
  intro O _ _ _ _ _ π hπ n hn hnU
  classical
  letI : Fintype (powQuot (IsLocalRing.ResidueField O) n) :=
    @Fintype.ofFinite _ (@Quotient.finite _ inferInstance
      (QuotientGroup.leftRel (powSubgroup (IsLocalRing.ResidueField O) n)))
  have h1 : ∀ u : Oˣ, Irreducible (tamePoly O π n u) := tamePoly_irred hπ hn
  have h2 : ∀ u v : Oˣ, Nonempty (TameExt O π n u ≃ₐ[FractionRing O] TameExt O π n v) ↔
      residueUnitsHom O u * (residueUnitsHom O v)⁻¹ ∈ powSubgroup (IsLocalRing.ResidueField O) n :=
    tame_algEquiv_iff hπ hn hnU
  have h3 : ∀ u : Oˣ, Nat.card (TameExt O π n u ≃ₐ[FractionRing O] TameExt O π n u) =
      Nat.gcd n (Fintype.card (IsLocalRing.ResidueField O) - 1) :=
    tame_card_aut_eq_gcd hπ hn hnU
  have h4 : ∀ u : Oˣ, ∃ (_ : Fact (Irreducible (tamePoly O π n u))),
      ∃ (b : Module.Basis (Fin n) O (integralClosure O (TameExt O π n u))),
        Associated (Algebra.discr O b) (π ^ (n - 1)) :=
    fun u => ⟨⟨h1 u⟩, tame_pb_and_discr hπ hn hnU u⟩
  have hcard_q : Fintype.card (powQuot (IsLocalRing.ResidueField O) n) =
      Nat.gcd n (Fintype.card (IsLocalRing.ResidueField O) - 1) := by
    rw [← Nat.card_eq_fintype_card]
    exact card_powQuot_eq_gcd (IsLocalRing.ResidueField O) hn
  refine ⟨h1, h2, h3, h4, ?_⟩
  intro rep _
  set q : ℕ := Fintype.card (IsLocalRing.ResidueField O)
  set g : ℕ := Nat.gcd n (q - 1)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg_ne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hsum_all : (∑ c : powQuot (IsLocalRing.ResidueField O) n,
      (1 : ℚ) / ((Nat.card (TameExt O π n (rep c) ≃ₐ[FractionRing O] TameExt O π n (rep c)) : ℚ) *
        (q : ℚ) ^ (n - 1))) = 1 / (q : ℚ) ^ (n - 1) := by
    simp_rw [h3]
    rw [Finset.sum_const, Finset.card_univ, hcard_q, nsmul_eq_mul]
    field_simp [hg_ne]
  have hsum_d : ∀ d : ℕ, (∑ c : powQuot (IsLocalRing.ResidueField O) n,
      if Nat.card (TameExt O π n (rep c) ≃ₐ[FractionRing O] TameExt O π n (rep c)) = d then
        (1 : ℚ) / ((Nat.card (TameExt O π n (rep c) ≃ₐ[FractionRing O] TameExt O π n (rep c)) : ℚ) *
          (q : ℚ) ^ (n - 1)) else 0) =
      if d = g then 1 / (q : ℚ) ^ (n - 1) else 0 := by
    intro d
    simp_rw [h3]
    by_cases hdg : d = g
    · subst hdg; simp [Finset.sum_const, Finset.card_univ, hcard_q, nsmul_eq_mul]; field_simp [hg_ne]
    · simp [hdg, Ne.symm hdg]
  refine ⟨hsum_all, hsum_d, ?_⟩
  intro hn4
  have h2_ne : (2 : IsLocalRing.ResidueField O) ≠ 0 := by
    have h4u : IsUnit ((4 : ℕ) : O) := by simpa [hn4] using hnU
    have h4r : IsUnit (4 : IsLocalRing.ResidueField O) := by
      have h := h4u.map (IsLocalRing.residue O)
      rwa [map_natCast, Nat.cast_ofNat] at h
    intro h20
    apply h4r.ne_zero
    calc (4 : IsLocalRing.ResidueField O) = 2 * 2 := by norm_num
      _ = 0 := by rw [h20, zero_mul]
  have hq_odd : q % 2 = 1 := by
    obtain ⟨p, hchar, k, hp, hk⟩ := FiniteField.card' (IsLocalRing.ResidueField O)
    have hp_ne2 : p ≠ 2 := by
      intro hp2
      haveI : CharP (IsLocalRing.ResidueField O) 2 := hp2 ▸ hchar
      exact h2_ne (CharP.cast_eq_zero _ 2)
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_ne2
    have hpow_odd : p ^ (k : ℕ) % 2 = 1 := by
      rw [Nat.pow_mod, hp_odd, one_pow]; rfl
    change q % 2 = 1
    rwa [show q = p ^ (k : ℕ) from hk]
  have hmod4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  have hg4 : g = if q % 4 = 1 then 4 else 2 := by
    rcases hmod4 with h1 | h3'
    · rw [if_pos h1]
      change Nat.gcd n (q - 1) = 4
      rw [hn4]
      exact Nat.gcd_eq_left (by omega : 4 ∣ q - 1)
    · rw [if_neg (by omega : q % 4 ≠ 1)]
      change Nat.gcd n (q - 1) = 2
      rw [hn4, Nat.gcd_rec, show (q - 1) % 4 = 2 by omega]
      norm_num
  have h1' := hsum_d 1
  have h2' := hsum_d 2
  have h4' := hsum_d 4
  have hpow3 : n - 1 = 3 := by omega
  rw [hpow3] at h1' h2' h4'
  refine ⟨?_, ?_, ?_⟩
  · rw [h1', hg4]; rcases hmod4 with h | h <;> simp [h]
  · rw [h2', hg4]; rcases hmod4 with h | h <;> simp [h]
  · rw [h4', hg4]; rcases hmod4 with h | h <;> simp [h]

import OMAStatements.S_mo_286680
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Polynomial

private noncomputable def quinticInt : Polynomial ℤ :=
  X ^ 5 - C 4 * X + C 2

private noncomputable def quinticRat : Polynomial ℚ :=
  X ^ 5 - C 4 * X + C 2

private lemma quinticRat_eq_map : quinticRat = quinticInt.map (Int.castRingHom ℚ) := by
  rw [quinticRat, quinticInt]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  norm_num

private lemma quinticInt_natDegree : quinticInt.natDegree = 5 := by
  unfold quinticInt
  compute_degree!

private lemma quinticRat_natDegree : quinticRat.natDegree = 5 := by
  unfold quinticRat
  compute_degree!

private lemma quinticInt_monic : quinticInt.Monic := by
  rw [Monic, leadingCoeff, quinticInt_natDegree]
  unfold quinticInt
  simp [coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]

private lemma quinticInt_irreducible : Irreducible quinticInt := by
  have hP : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr (Nat.prime_iff_prime_int.mp Nat.prime_two)
  apply irreducible_of_eisenstein_criterion hP
  · rw [quinticInt_monic.leadingCoeff]
    intro hmem
    rw [Ideal.mem_span_singleton] at hmem
    omega
  · intro n hn
    have hlt : n < 5 := by
      have : quinticInt.degree = 5 := by
        rw [degree_eq_natDegree quinticInt_monic.ne_zero, quinticInt_natDegree]; rfl
      rw [this] at hn
      exact_mod_cast hn
    rw [Ideal.mem_span_singleton]
    have hcoeff : quinticInt.coeff n =
        if n = 5 then 1 else if n = 1 then -4 else if n = 0 then 2 else 0 := by
      unfold quinticInt
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      split_ifs <;> omega
    rw [hcoeff]
    split_ifs <;> omega
  · rw [degree_eq_natDegree quinticInt_monic.ne_zero, quinticInt_natDegree]
    decide
  · intro hmem
    have hsq : (Ideal.span {(2 : ℤ)}) ^ 2 = Ideal.span {(4 : ℤ)} := by
      rw [Ideal.span_singleton_pow]; norm_num
    rw [hsq, Ideal.mem_span_singleton] at hmem
    have h0 : quinticInt.coeff 0 = 2 := by
      unfold quinticInt
      simp [coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    rw [h0] at hmem
    omega
  · exact quinticInt_monic.isPrimitive

private lemma quinticRat_irreducible : Irreducible quinticRat := by
  rw [quinticRat_eq_map]
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast quinticInt_monic.isPrimitive).mp
    quinticInt_irreducible

private lemma two_le_card_real_roots : 2 ≤ Fintype.card (quinticRat.rootSet ℝ) := by
  let g : ℝ → ℝ := fun x => x ^ 5 - 4 * x + 2
  have hg_cont : Continuous g := by fun_prop
  have hg_eval : ∀ x : ℝ, aeval x quinticRat = g x := by
    intro x
    simp [quinticRat, g]
  have h1 : (0 : ℝ) ∈ Set.Icc (g (-2)) (g 0) := by
    simp only [g, Set.mem_Icc]; norm_num
  obtain ⟨r₁, ⟨hr1_lo, hr1_hi⟩, hr1_eq⟩ :=
    intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ 0) hg_cont.continuousOn h1
  have h2 : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := by
    simp only [g, Set.mem_Icc]; norm_num
  obtain ⟨r₂, ⟨hr2_lo, hr2_hi⟩, hr2_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hg_cont.continuousOn h2
  have hr1_ne0 : r₁ ≠ 0 := by
    intro h0; rw [h0] at hr1_eq; norm_num [g] at hr1_eq
  have hr2_ne0 : r₂ ≠ 0 := by
    intro h0; rw [h0] at hr2_eq; norm_num [g] at hr2_eq
  have hr1_ne_r2 : r₁ ≠ r₂ := by
    have : r₁ < 0 := lt_of_le_of_ne hr1_hi hr1_ne0
    have : 0 < r₂ := lt_of_le_of_ne hr2_lo hr2_ne0.symm
    linarith
  have hp0 : quinticRat ≠ 0 := quinticRat_irreducible.ne_zero
  have hr1_mem : r₁ ∈ quinticRat.rootSet ℝ := by
    rw [mem_rootSet_of_ne hp0, hg_eval]; exact hr1_eq
  have hr2_mem : r₂ ∈ quinticRat.rootSet ℝ := by
    rw [mem_rootSet_of_ne hp0, hg_eval]; exact hr2_eq
  have hcard : ({⟨r₁, hr1_mem⟩, ⟨r₂, hr2_mem⟩} : Finset (quinticRat.rootSet ℝ)).card = 2 := by
    rw [Finset.card_pair]
    intro heq
    exact hr1_ne_r2 (congrArg Subtype.val heq)
  rw [← hcard]
  exact Finset.card_le_univ _

private lemma card_real_roots_lt_five : Fintype.card (quinticRat.rootSet ℝ) < 5 := by
  by_contra hge
  push Not at hge
  have hmap_deg : (quinticRat.map (algebraMap ℚ ℝ)).natDegree = 5 := by
    rw [natDegree_map, quinticRat_natDegree]
  have hmap_monic : (quinticRat.map (algebraMap ℚ ℝ)).Monic := by
    rw [quinticRat_eq_map, Polynomial.map_map]
    exact quinticInt_monic.map _
  have hroots_le : Fintype.card (quinticRat.rootSet ℝ) ≤ 5 := by
    rw [← hmap_deg]
    simp_rw [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
    calc (quinticRat.map (algebraMap ℚ ℝ)).roots.toFinset.card
        ≤ (quinticRat.map (algebraMap ℚ ℝ)).roots.card := Multiset.toFinset_card_le _
      _ ≤ (quinticRat.map (algebraMap ℚ ℝ)).natDegree := card_roots' _
  have hcard5 : Fintype.card (quinticRat.rootSet ℝ) = 5 := le_antisymm hroots_le hge
  let e : Fin 5 ≃ quinticRat.rootSet ℝ := (Fintype.equivFinOfCardEq hcard5).symm
  let r : Fin 5 → ℝ := fun i => (e i).1
  have hr_inj : Function.Injective r := Subtype.val_injective.comp e.injective
  have hr_root : ∀ i : Fin 5, (quinticRat.map (algebraMap ℚ ℝ)).IsRoot (r i) := by
    intro i
    have hmem := (e i).2
    rw [mem_rootSet_of_ne quinticRat_irreducible.ne_zero] at hmem
    rw [IsRoot, eval_map]
    exact hmem
  let q : Polynomial ℝ := ∏ i : Fin 5, (X - C (r i))
  have hq_monic : q.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have hq_deg : q.natDegree = 5 := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp
  have hq_dvd : q ∣ quinticRat.map (algebraMap ℚ ℝ) := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      exact pairwise_coprime_X_sub_C hr_inj hij
    · intro i _
      exact dvd_iff_isRoot.mpr (hr_root i)
  rcases hq_dvd with ⟨c, hc⟩
  have hc0 : c ≠ 0 := fun h => hmap_monic.ne_zero (by rw [hc, h, mul_zero])
  have hc_deg : c.natDegree = 0 := by
    have := natDegree_mul hq_monic.ne_zero hc0
    rw [← hc, hmap_deg, hq_deg] at this
    omega
  have hc_one : c = 1 := by
    have hlc : c.leadingCoeff = 1 := by
      have := hmap_monic.leadingCoeff
      rw [hc, leadingCoeff_mul, hq_monic.leadingCoeff, one_mul] at this
      exact this
    rw [eq_C_of_natDegree_eq_zero hc_deg]
    have h0 : c.coeff 0 = 1 := by rwa [leadingCoeff, hc_deg] at hlc
    rw [h0, map_one]
  set s1 : ℝ := r 0 + r 1 + r 2 + r 3 + r 4
  set s2 : ℝ := r 0 * r 1 + r 0 * r 2 + r 0 * r 3 + r 0 * r 4 +
      r 1 * r 2 + r 1 * r 3 + r 1 * r 4 + r 2 * r 3 + r 2 * r 4 + r 3 * r 4
  set s3 : ℝ := r 0 * r 1 * r 2 + r 0 * r 1 * r 3 + r 0 * r 1 * r 4 +
      r 0 * r 2 * r 3 + r 0 * r 2 * r 4 + r 0 * r 3 * r 4 +
      r 1 * r 2 * r 3 + r 1 * r 2 * r 4 + r 1 * r 3 * r 4 + r 2 * r 3 * r 4
  set s4 : ℝ := r 0 * r 1 * r 2 * r 3 + r 0 * r 1 * r 2 * r 4 +
      r 0 * r 1 * r 3 * r 4 + r 0 * r 2 * r 3 * r 4 + r 1 * r 2 * r 3 * r 4
  set s5 : ℝ := r 0 * r 1 * r 2 * r 3 * r 4
  have hfact : quinticRat.map (algebraMap ℚ ℝ) =
      X ^ 5 - C s1 * X ^ 4 + C s2 * X ^ 3 - C s3 * X ^ 2 + C s4 * X - C s5 := by
    have hprod : quinticRat.map (algebraMap ℚ ℝ) =
        (X - C (r 0)) * (X - C (r 1)) * (X - C (r 2)) * (X - C (r 3)) * (X - C (r 4)) := by
      rw [hc, hc_one, mul_one]
      simp [q, Fin.prod_univ_five, mul_assoc]
    rw [hprod]
    simp only [s1, s2, s3, s4, s5, map_add, map_mul]
    ring
  have he1 : s1 = 0 := by
    have h4 := congrArg (fun p : Polynomial ℝ => p.coeff 4) hfact
    have hlhs : (quinticRat.map (algebraMap ℚ ℝ)).coeff 4 = 0 := by
      simp [quinticRat, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    have hrhs : (X ^ 5 - C s1 * X ^ 4 + C s2 * X ^ 3 - C s3 * X ^ 2 + C s4 * X - C s5).coeff 4 =
        -s1 := by
      simp [coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    linarith
  have he2 : s2 = 0 := by
    have h3 := congrArg (fun p : Polynomial ℝ => p.coeff 3) hfact
    have hlhs : (quinticRat.map (algebraMap ℚ ℝ)).coeff 3 = 0 := by
      simp [quinticRat, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    have hrhs : (X ^ 5 - C s1 * X ^ 4 + C s2 * X ^ 3 - C s3 * X ^ 2 + C s4 * X - C s5).coeff 3 =
        s2 := by
      simp [coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    linarith
  have hsum_sq : r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 + r 3 ^ 2 + r 4 ^ 2 = 0 := by
    have hid : r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 + r 3 ^ 2 + r 4 ^ 2 = s1 ^ 2 - 2 * s2 := by
      simp only [s1, s2]; ring
    rw [hid, he1, he2]; norm_num
  have hr0 : r 0 = 0 := by
    have h0 := sq_nonneg (r 0)
    have h1 := sq_nonneg (r 1)
    have h2 := sq_nonneg (r 2)
    have h3 := sq_nonneg (r 3)
    have h4 := sq_nonneg (r 4)
    nlinarith
  have hroot0 := hr_root 0
  rw [hr0, IsRoot, eval_map] at hroot0
  simp [quinticRat] at hroot0

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286680.main) := by
  intro h
  have : IsSplittingField ℚ quinticRat.SplittingField quinticRat :=
    Polynomial.IsSplittingField.splittingField quinticRat
  have : IsGalois ℚ quinticRat.SplittingField :=
    IsGalois.of_separable_splitting_field quinticRat_irreducible.separable
  have hnot_solv : ¬ Group.IsSolvable (quinticRat.SplittingField ≃ₐ[ℚ] quinticRat.SplittingField) := by
    have hcardC : Fintype.card (quinticRat.rootSet ℂ) = 5 := by
      simp_rw [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
      rw [Multiset.toFinset_card_of_nodup, ← Splits.natDegree_eq_card_roots, natDegree_map,
        quinticRat_natDegree]
      · exact IsAlgClosed.splits _
      · exact nodup_roots ((separable_map (algebraMap ℚ ℂ)).mpr quinticRat_irreducible.separable)
    have : Fact (Polynomial.map (algebraMap ℚ ℂ) quinticRat).Splits := ⟨IsAlgClosed.splits _⟩
    have hbij := Polynomial.Gal.galActionHom_bijective_of_prime_degree'
      quinticRat_irreducible
      (by rw [quinticRat_natDegree]; exact Nat.prime_five)
      (by have := card_real_roots_lt_five; omega)
      (by have := two_le_card_real_roots; omega)
    let eGal : quinticRat.Gal ≃* Equiv.Perm (quinticRat.rootSet ℂ) :=
      MulEquiv.ofBijective (Polynomial.Gal.galActionHom quinticRat ℂ) hbij
    let ePerm : Equiv.Perm (quinticRat.rootSet ℂ) ≃* Equiv.Perm (Fin 5) :=
      { toEquiv := Equiv.permCongr (Fintype.equivFinOfCardEq hcardC)
        map_mul' := fun σ τ => by ext x; simp [Equiv.permCongr] }
    intro hsolv
    have : Group.IsSolvable quinticRat.Gal := hsolv
    have hsolv5 : Group.IsSolvable (Equiv.Perm (Fin 5)) :=
      Group.isSolvable_of_surjective (f := (eGal.trans ePerm).toMonoidHom)
        (eGal.trans ePerm).surjective
    exact Equiv.Perm.not_isSolvable_fin_5 hsolv5
  obtain ⟨B, _, _, f, m, _, hgal, hsolv⟩ := h quinticRat.SplittingField
  let _ : Field (B ⧸ m) := Ideal.Quotient.field m
  let g : quinticRat.SplittingField →ₐ[ℚ] (B ⧸ m) := (Ideal.Quotient.mkₐ ℚ m).comp f
  let _ : Algebra quinticRat.SplittingField (B ⧸ m) := g.toAlgebra
  have : IsScalarTower ℚ quinticRat.SplittingField (B ⧸ m) :=
    IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  have : IsGalois ℚ (B ⧸ m) := hgal
  have : Group.IsSolvable ((B ⧸ m) ≃ₐ[ℚ] (B ⧸ m)) := hsolv
  have hsurj : Function.Surjective
      (AlgEquiv.restrictNormalHom quinticRat.SplittingField :
        ((B ⧸ m) ≃ₐ[ℚ] (B ⧸ m)) →
          (quinticRat.SplittingField ≃ₐ[ℚ] quinticRat.SplittingField)) :=
    AlgEquiv.restrictNormalHom_surjective (B ⧸ m)
  exact hnot_solv (Group.isSolvable_of_surjective hsurj)

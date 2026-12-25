import OMAStatements.S_mo_258088
import Mathlib

open OMA.S_mo_258088
open scoped Cardinal

section Helpers

private lemma exists_algIndep_fin (n : ℕ) :
    ∃ c : Fin n → ℂ, AlgebraicIndependent ℚ c := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hR : #ℚ ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr inferInstance
  have hK : ℵ₀ < #ℂ := by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  have hcard : #ℂ = #s :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' (R := ℚ) (K' := ℂ)
      (v' := (Subtype.val : s → ℂ)) hs hR hK
  have hinf : Infinite s := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have hlt : #s < ℵ₀ := Cardinal.lt_aleph0_of_finite s
    rw [← hcard, Cardinal.mk_complex] at hlt
    exact not_lt_of_ge Cardinal.aleph0_lt_continuum.le hlt
  letI : Infinite s := hinf
  let f : Fin n ↪ s := (Fin.valEmbedding : Fin n ↪ ℕ).trans (Infinite.natEmbedding s)
  exact ⟨fun i => (f i).1, hs.1.comp f f.injective⟩

private lemma not_mem_adjoin_of_algIndep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℂ) (hc : AlgebraicIndependent ℚ c)
    (B : Finset ι) (params : Finset ℂ) (hlt : params.card < B.card)
    (hmem : ∀ b ∈ B, c b ∈ Algebra.adjoin ℚ ((c '' ((Bᶜ : Finset ι) : Set ι)) ∪ (params : Set ℂ))) :
    False := by
  let s : Set ℂ := (c '' ((Bᶜ : Finset ι) : Set ι)) ∪ (params : Set ℂ)
  let A : Subalgebra ℚ ℂ := Algebra.adjoin ℚ s
  have hall : ∀ i : ι, c i ∈ A := fun i => by
    by_cases hi : i ∈ B
    · exact hmem i hi
    · exact Algebra.subset_adjoin (Or.inl ⟨i, Finset.mem_coe.mpr (Finset.mem_compl.mpr hi), rfl⟩)
  let c' : ι → A := fun i => ⟨c i, hall i⟩
  have hc' : AlgebraicIndependent ℚ c' := by
    rw [algebraicIndependent_iff_injective_aeval] at hc ⊢
    intro p q hpq
    apply hc
    have hv := congr_arg A.val hpq
    change A.val (MvPolynomial.aeval c' p) = A.val (MvPolynomial.aeval c' q) at hv
    have hmap : ∀ r : MvPolynomial ι ℚ, A.val (MvPolynomial.aeval c' r) = MvPolynomial.aeval c r := by
      intro r
      have h := AlgHom.comp_apply A.val (MvPolynomial.aeval c') r
      have heq : A.val.comp (MvPolynomial.aeval c') = MvPolynomial.aeval c := by
        apply MvPolynomial.algHom_ext; intro i
        simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]; rfl
      rw [← h, heq]
    rwa [hmap, hmap] at hv
  have hle1 : (Fintype.card ι : Cardinal) ≤ Algebra.trdeg ℚ A := by
    have := hc'.lift_cardinalMk_le_trdeg
    simpa [Cardinal.mk_fintype] using this
  let s' : Set A := Subtype.val ⁻¹' s
  have htop : Algebra.adjoin ℚ s' = ⊤ := by
    apply le_antisymm le_top
    rintro ⟨x, hx⟩ _
    have hx' : x ∈ (Algebra.adjoin ℚ s' |>.map A.val) := by
      have heq : (Algebra.adjoin ℚ s').map A.val = Algebra.adjoin ℚ (A.val '' s') :=
        AlgHom.map_adjoin A.val s'
      rw [heq]
      have himg : A.val '' s' = s := by
        ext y; constructor
        · rintro ⟨⟨z, _⟩, hz, rfl⟩; exact hz
        · intro hy; exact ⟨⟨y, Algebra.subset_adjoin hy⟩, hy, rfl⟩
      rw [himg]; exact hx
    rcases hx' with ⟨⟨y, hy⟩, hy_mem, hy_eq⟩
    change y = x at hy_eq
    subst hy_eq
    exact hy_mem
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℚ s') A := by
    rw [htop]
    exact ⟨fun x => isAlgebraic_algebraMap (R := (⊤ : Subalgebra ℚ A)) (A := A) ⟨x, trivial⟩⟩
  have hle2 : Algebra.trdeg ℚ A ≤ #s' := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ s'
  have hs'_card : #s' ≤ #s := by
    refine Cardinal.mk_le_of_injective (f := fun x : s' => (⟨x.1.1, x.2⟩ : s)) ?_
    intro x y h
    apply Subtype.ext; apply Subtype.ext
    exact congr_arg (fun z : s => z.1) h
  let sf : Finset ℂ := (Bᶜ).image c ∪ params
  have hs_eq : s = (sf : Set ℂ) := by
    simp [s, sf, Finset.coe_union, Finset.coe_image]
  have hs_card : #s ≤ (sf.card : Cardinal) := by
    rw [hs_eq]; exact le_of_eq Cardinal.mk_coe_finset
  have hsf_le : sf.card ≤ (Bᶜ).card + params.card := by
    calc sf.card ≤ ((Bᶜ).image c).card + params.card := Finset.card_union_le _ _
      _ ≤ (Bᶜ).card + params.card := Nat.add_le_add_right Finset.card_image_le _
  have hsum : (Bᶜ).card + B.card = Fintype.card ι := Finset.card_compl_add_card B
  have hfinal : (Fintype.card ι : Cardinal) ≤ ((Bᶜ).card + params.card : ℕ) :=
    hle1.trans (hle2.trans (hs'_card.trans (hs_card.trans (Nat.cast_le.mpr hsf_le))))
  have hnat : Fintype.card ι ≤ (Bᶜ).card + params.card := Nat.cast_le.mp hfinal
  omega

private noncomputable def degSet (d : ℕ) : Finset (Fin 4 →₀ ℕ) :=
  let S := (Finset.range (d + 1)).product
    ((Finset.range (d + 1)).product ((Finset.range (d + 1)).product (Finset.range (d + 1))))
  (S.filter (fun t => t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = d)).image
    (fun t => Finsupp.single 0 t.1 + Finsupp.single 1 t.2.1 +
              Finsupp.single 2 t.2.2.1 + Finsupp.single 3 t.2.2.2)

private lemma mem_degSet_iff (d : ℕ) (e : Fin 4 →₀ ℕ) :
    e ∈ degSet d ↔ e 0 + e 1 + e 2 + e 3 = d := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨⟨a, b, c, g⟩, ht, rfl⟩
    have hsum : a + b + c + g = d := (Finset.mem_filter.mp ht).2
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, zero_add]
    exact hsum
  · intro h
    refine Finset.mem_image.mpr ⟨(e 0, e 1, e 2, e 3), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨?_, h⟩
      simp only [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range]
      exact ⟨by omega, by omega, by omega, by omega⟩
    · ext i; fin_cases i <;> simp [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne]

private lemma sum_eq_of_mem_degSet {d : ℕ} {e : Fin 4 →₀ ℕ} (he : e ∈ degSet d) :
    e.sum (fun _ k => k) = d := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]
  exact (mem_degSet_iff d e).mp he

private lemma prod_pow_eval (v : Fin 4 → ℂ) (e : Fin 4 →₀ ℕ) :
    MvPolynomial.eval v (MvPolynomial.monomial e (1 : ℂ)) =
      v 0 ^ e 0 * v 1 ^ e 1 * v 2 ^ e 2 * v 3 ^ e 3 := by
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_four]

private lemma eval_poly (d : ℕ) (c : degSet d → ℂ) (v : Fin 4 → ℂ) :
    MvPolynomial.eval v (∑ e : degSet d, MvPolynomial.monomial e.1 (c e)) =
      ∑ e : degSet d, c e * (v 0 ^ e.1 0 * v 1 ^ e.1 1 * v 2 ^ e.1 2 * v 3 ^ e.1 3) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_four]

private lemma eval_pderiv_poly (d : ℕ) (c : degSet d → ℂ) (i : Fin 4) (v : Fin 4 → ℂ) :
    MvPolynomial.eval v (MvPolynomial.pderiv i (∑ e : degSet d, MvPolynomial.monomial e.1 (c e))) =
      ∑ e : degSet d, c e *
        ((e.1 i : ℂ) * v i ^ (e.1 i - 1) * ∏ j ∈ Finset.univ.erase i, v j ^ e.1 j) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.eval_monomial, mul_comm (c e)]
  have hprod : (e.1 - Finsupp.single i 1).prod (fun j k => v j ^ k) =
      v i ^ (e.1 i - 1) * ∏ j ∈ Finset.univ.erase i, v j ^ e.1 j := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [Finsupp.tsub_apply, Finsupp.single_eq_same]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne.symm, Nat.sub_zero]
  rw [hprod]
  push_cast
  ring

private lemma two_pivots {u v : Fin 4 → ℂ} (hli : LinearIndependent ℂ ![u, v]) :
    ∃ (i j : Fin 4) (u' v' : Fin 4 → ℂ),
      i ≠ j ∧ u' i = 1 ∧ u' j = 0 ∧ v' i = 0 ∧ v' j = 1 ∧
      (∀ s t : ℂ, ∃ s' t' : ℂ, s • u' + t • v' = s' • u + t' • v) := by
  have hu0 : u ≠ 0 := by
    intro h0
    have := hli.ne_zero 0
    exact this h0
  obtain ⟨i, hui⟩ : ∃ i : Fin 4, u i ≠ 0 := by
    by_contra h; push Not at h; exact hu0 (funext h)
  let u1 : Fin 4 → ℂ := (u i)⁻¹ • u
  let v1 : Fin 4 → ℂ := v - v i • u1
  have hu1_i : u1 i = 1 := by simp [u1, inv_mul_cancel₀ hui]
  have hv1_i : v1 i = 0 := by simp [v1, hu1_i]
  have hv1_ne : v1 ≠ 0 := by
    intro h0
    have heq : v = (v i * (u i)⁻¹) • u := by
      have : v = v i • u1 := sub_eq_zero.mp h0
      simpa [u1, smul_smul] using this
    by_cases hvi0 : v i = 0
    · rw [hvi0, zero_mul, zero_smul] at heq
      exact hli.ne_zero 1 heq
    · let lam : ℂ := v i * (u i)⁻¹
      have hcoeff_ne : lam ≠ 0 := mul_ne_zero hvi0 (inv_ne_zero hui)
      have heq' : v = lam • u := heq
      have hdep := (linearIndependent_fin2.mp hli).2 lam⁻¹
      apply hdep
      change lam⁻¹ • v = u
      rw [heq', smul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul]
  obtain ⟨j, hv1j⟩ : ∃ j : Fin 4, v1 j ≠ 0 := by
    by_contra h; push Not at h; exact hv1_ne (funext h)
  have hij : i ≠ j := fun heq => hv1j (heq ▸ hv1_i)
  let v' : Fin 4 → ℂ := (v1 j)⁻¹ • v1
  let u' : Fin 4 → ℂ := u1 - u1 j • v'
  refine ⟨i, j, u', v', hij, ?_, ?_, ?_, ?_, ?_⟩
  · simp [u', v', hu1_i, hv1_i]
  · simp [u', v', inv_mul_cancel₀ hv1j]
  · simp [v', hv1_i]
  · simp [v', inv_mul_cancel₀ hv1j]
  · intro s t
    refine ⟨s * (u i)⁻¹ - (t - s * u1 j) * (v1 j)⁻¹ * v i * (u i)⁻¹,
            (t - s * u1 j) * (v1 j)⁻¹, ?_⟩
    ext k
    simp only [u', v', v1, u1, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma prod_eval_line (d : ℕ) (c : degSet d → ℂ) (i j : Fin 4) (hij : i ≠ j)
    (u' v' : Fin 4 → ℂ) (hui : u' i = 1) (huj : u' j = 0) (hvi : v' i = 0) (hvj : v' j = 1)
    (hvan : ∀ s t : ℂ, MvPolynomial.eval (s • u' + t • v')
      (∑ e : degSet d, MvPolynomial.monomial e.1 (c e)) = 0) :
    ∀ k : Fin (d + 1),
      Polynomial.coeff (MvPolynomial.eval₂ Polynomial.C
        (fun l : Fin 4 => Polynomial.C (u' l) + Polynomial.C (v' l) * Polynomial.X)
        (∑ e : degSet d, MvPolynomial.monomial e.1 (c e))) k.1 = 0 := by
  intro k
  have hpoly_zero : MvPolynomial.eval₂ Polynomial.C
      (fun l : Fin 4 => Polynomial.C (u' l) + Polynomial.C (v' l) * Polynomial.X)
      (∑ e : degSet d, MvPolynomial.monomial e.1 (c e)) = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_zero]
    change Polynomial.evalRingHom t (MvPolynomial.eval₂ Polynomial.C _ _) = 0
    rw [MvPolynomial.hom_eval₂]
    have hcomp1 : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by
      ext x; simp
    have hcomp2 : (fun l : Fin 4 => Polynomial.evalRingHom t
        (Polynomial.C (u' l) + Polynomial.C (v' l) * Polynomial.X)) =
        ((1 : ℂ) • u' + t • v') := by
      funext l
      simp only [Pi.add_apply, Pi.smul_apply, one_smul, smul_eq_mul, map_add, map_mul,
        Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X, mul_comm]
    rw [hcomp1, hcomp2]
    change MvPolynomial.eval₂ (RingHom.id ℂ) ((1 : ℂ) • u' + t • v')
      (∑ e : degSet d, MvPolynomial.monomial e.1 (c e)) = 0
    rw [MvPolynomial.eval₂_id]
    exact hvan 1 t
  rw [hpoly_zero, Polynomial.coeff_zero]

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_258088.main := by
  intro d hd
  let N := Fintype.card (degSet d)
  let eqv : Fin N ≃ degSet d := (Fintype.equivFin (degSet d)).symm
  obtain ⟨c0, hc0⟩ := exists_algIndep_fin N
  let c : degSet d → ℂ := fun e => c0 (eqv.symm e)
  have hc : AlgebraicIndependent ℚ c := hc0.comp eqv.symm eqv.symm.injective
  let F : MvPolynomial (Fin 4) ℂ := ∑ e : degSet d, MvPolynomial.monomial e.1 (c e)
  have hFne : F ≠ 0 := by
    intro h0
    let e0_raw : Fin 4 →₀ ℕ := Finsupp.single 0 d
    have he0 : e0_raw ∈ degSet d := by rw [mem_degSet_iff]; simp [e0_raw]
    let e0 : degSet d := ⟨e0_raw, he0⟩
    have hc_zero : c e0 = 0 := by
      have := congr_arg (MvPolynomial.coeff e0_raw) h0
      rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum, Finset.sum_eq_single e0] at this
      · simpa [e0] using this
      · intro e _ hne
        rw [MvPolynomial.coeff_monomial]
        have : e.1 ≠ e0_raw := fun h => hne (Subtype.ext h)
        simp [this]
      · intro hnot; exact absurd (Finset.mem_univ e0) hnot
    exact hc.ne_zero e0 hc_zero
  have hFhom : F.IsHomogeneous d := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e _ => ?_
    exact MvPolynomial.isHomogeneous_monomial (c e) (sum_eq_of_mem_degSet e.2)
  have hsmooth : ∀ v : Fin 4 → ℂ, v ≠ 0 → ∃ i : Fin 4, MvPolynomial.eval v (MvPolynomial.pderiv i F) ≠ 0 := by
    intro v hv
    by_contra hall
    push Not at hall
    obtain ⟨p, hvp⟩ : ∃ p : Fin 4, v p ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    let w : Fin 4 → ℂ := (v p)⁻¹ • v
    have hwp : w p = 1 := by simp [w, inv_mul_cancel₀ hvp]
    have hpd_w : ∀ i : Fin 4, MvPolynomial.eval w (MvPolynomial.pderiv i F) = 0 := by
      intro i
      have hhom_p : (MvPolynomial.pderiv i F).IsHomogeneous (d - 1) :=
        hFhom.pderiv
      have hsmul : MvPolynomial.eval ((v p)⁻¹ • v) (MvPolynomial.pderiv i F) =
          (v p)⁻¹ ^ (d - 1) * MvPolynomial.eval v (MvPolynomial.pderiv i F) := by
        rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hwt : ∑ l ∈ m.support, m l = d - 1 := by
          have := hhom_p (MvPolynomial.mem_support_iff.mp hm)
          simpa [Finsupp.weight_apply, Finsupp.sum] using this
        have hprod : ∏ l ∈ m.support, ((v p)⁻¹ * v l) ^ m l =
            (v p)⁻¹ ^ (d - 1) * ∏ l ∈ m.support, v l ^ m l := by
          simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hwt]
        change MvPolynomial.coeff m _ * ∏ l ∈ m.support, ((v p)⁻¹ * v l) ^ m l = _
        rw [hprod]; ring
      rw [hall i, mul_zero] at hsmul
      exact hsmul
    let badExp : Fin 4 → Fin 4 →₀ ℕ := fun i => Finsupp.single p (d - 1) + Finsupp.single i 1
    have hbad_mem : ∀ i : Fin 4, badExp i ∈ degSet d := fun i => by
      rw [mem_degSet_iff]
      have hsum : ∑ l : Fin 4, badExp i l = d := by
        simp only [badExp, Finsupp.add_apply, Finset.sum_add_distrib,
          Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        omega
      simpa [Fin.sum_univ_four] using hsum
    let bad : Fin 4 → degSet d := fun i => ⟨badExp i, hbad_mem i⟩
    have hbad_inj : Function.Injective bad := by
      intro i j hij
      have heq := congr_arg (fun e : degSet d => e.1 i) hij
      by_contra hne
      simp [bad, badExp, Finsupp.add_apply, Finsupp.single_apply, hne] at heq
    let B : Finset (degSet d) := Finset.univ.image bad
    have hB_card : B.card = 4 := by
      rw [Finset.card_image_of_injective _ hbad_inj, Finset.card_fin]
    let params : Finset ℂ := (Finset.univ.erase p).image w
    have hp_card : params.card < B.card := by
      have h1 : params.card ≤ (Finset.univ.erase p).card := Finset.card_image_le
      have h2 : (Finset.univ.erase p).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_fin]
      omega
    let A : Subalgebra ℚ ℂ := Algebra.adjoin ℚ ((c '' ((Bᶜ : Finset (degSet d)) : Set (degSet d))) ∪ (params : Set ℂ))
    have hw_mem : ∀ j : Fin 4, w j ∈ A := fun j => by
      by_cases hjp : j = p
      · subst hjp; rw [hwp]; exact A.one_mem
      · exact Algebra.subset_adjoin (Or.inr (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hjp, Finset.mem_univ j⟩, rfl⟩)))
    have hc_other_mem : ∀ e : degSet d, e ∉ B → c e ∈ A := fun e he =>
      Algebra.subset_adjoin (Or.inl ⟨e, Finset.mem_coe.mpr (Finset.mem_compl.mpr he), rfl⟩)
    have hterm_other : ∀ (i : Fin 4) (e : degSet d), e ∉ B →
        c e * ((e.1 i : ℂ) * w i ^ (e.1 i - 1) * ∏ j ∈ Finset.univ.erase i, w j ^ e.1 j) ∈ A := by
      intro i e he
      refine A.mul_mem (hc_other_mem e he) (A.mul_mem (A.mul_mem ?_ (A.pow_mem (hw_mem i) _)) ?_)
      · simpa using (algebraMap ℚ A (e.1 i : ℚ)).2
      · exact A.prod_mem fun j _ => A.pow_mem (hw_mem j) _
    have hne_mem : ∀ i : Fin 4, i ≠ p → c (bad i) ∈ A := by
      intro i hip
      have h0 := hpd_w i
      rw [eval_pderiv_poly] at h0
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ B)] at h0
      have hother_mem : ∑ e ∈ Finset.univ.filter (fun e => e ∉ B),
          c e * ((e.1 i : ℂ) * w i ^ (e.1 i - 1) * ∏ j ∈ Finset.univ.erase i, w j ^ e.1 j) ∈ A :=
        A.sum_mem fun e he => hterm_other i e (Finset.mem_filter.mp he).2
      have hBsum : ∑ e ∈ Finset.univ.filter (· ∈ B),
          c e * ((e.1 i : ℂ) * w i ^ (e.1 i - 1) * ∏ j ∈ Finset.univ.erase i, w j ^ e.1 j) = c (bad i) := by
        have hfB : Finset.univ.filter (· ∈ B) = B := by ext e; simp
        rw [hfB, Finset.sum_image (fun a _ b _ h => hbad_inj h)]
        rw [Finset.sum_eq_single i]
        · have hei : (bad i).1 i = 1 := by
            simp [bad, badExp, Finsupp.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne hip]
          have hprod : ∏ j ∈ Finset.univ.erase i, w j ^ (bad i).1 j = 1 := by
            refine Finset.prod_eq_one fun j hj => ?_
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            by_cases hjp : j = p
            · rw [hjp, hwp, one_pow]
            · have hej : (bad i).1 j = 0 := by
                simp only [bad, badExp, Finsupp.add_apply, Finsupp.single_apply,
                  Ne.symm hjp, Ne.symm hji, ↓reduceIte, add_zero]
              rw [hej, pow_zero]
          rw [hei, hprod]; simp
        · intro l _ hli
          by_cases hlp : l = p
          · rw [hlp]
            simp [bad, badExp, Finsupp.add_apply, Finsupp.single_apply, Ne.symm hip]
          · simp [bad, badExp, Finsupp.add_apply, Finsupp.single_apply, Ne.symm hip, hli]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      rw [hBsum] at h0
      have : c (bad i) = -(∑ e ∈ Finset.univ.filter (fun e => e ∉ B),
          c e * ((e.1 i : ℂ) * w i ^ (e.1 i - 1) * ∏ j ∈ Finset.univ.erase i, w j ^ e.1 j)) :=
        eq_neg_of_add_eq_zero_left h0
      rw [this]
      exact A.neg_mem hother_mem
    have hbad_mem_A : ∀ b ∈ B, c b ∈ A := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩
      by_cases hip : i = p
      · rw [hip]
        have h0 := hpd_w p
        rw [eval_pderiv_poly] at h0
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ B)] at h0
        have hother_mem : ∑ e ∈ Finset.univ.filter (fun e => e ∉ B),
            c e * ((e.1 p : ℂ) * w p ^ (e.1 p - 1) * ∏ j ∈ Finset.univ.erase p, w j ^ e.1 j) ∈ A :=
          A.sum_mem fun e he => hterm_other p e (Finset.mem_filter.mp he).2
        have hBsum : ∑ e ∈ Finset.univ.filter (· ∈ B),
            c e * ((e.1 p : ℂ) * w p ^ (e.1 p - 1) * ∏ j ∈ Finset.univ.erase p, w j ^ e.1 j) =
            (d : ℂ) * c (bad p) + ∑ l ∈ Finset.univ.erase p,
              c (bad l) * (((d - 1 : ℕ) : ℂ) * w l) := by
          have hfB : Finset.univ.filter (· ∈ B) = B := by ext e; simp
          rw [hfB, Finset.sum_image (fun a _ b _ h => hbad_inj h),
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)]
          congr 1
          · have hep : (bad p).1 p = d := by
              simp [bad, badExp, Finsupp.add_apply, Finsupp.single_eq_same]; omega
            have hprod : ∏ j ∈ Finset.univ.erase p, w j ^ (bad p).1 j = 1 := by
              refine Finset.prod_eq_one fun j hj => ?_
              have hjp : j ≠ p := (Finset.mem_erase.mp hj).1
              have hej : (bad p).1 j = 0 := by
                simp only [bad, badExp, Finsupp.add_apply, Finsupp.single_apply,
                  Ne.symm hjp, ↓reduceIte, add_zero]
              rw [hej, pow_zero]
            rw [hep, hwp, hprod]; ring
          · refine Finset.sum_congr rfl fun l hl => ?_
            have hlp : l ≠ p := (Finset.mem_erase.mp hl).1
            have hep : (bad l).1 p = d - 1 := by
              simp only [bad, badExp, Finsupp.add_apply, Finsupp.single_apply,
                hlp, ↓reduceIte, add_zero]
            have hprod : ∏ j ∈ Finset.univ.erase p, w j ^ (bad l).1 j = w l := by
              rw [Finset.prod_eq_single l]
              · have hel : (bad l).1 l = 1 := by
                  simp only [bad, badExp, Finsupp.add_apply, Finsupp.single_apply,
                    Ne.symm hlp, ↓reduceIte, zero_add]
                rw [hel, pow_one]
              · intro j hj hjl
                have hjp : j ≠ p := (Finset.mem_erase.mp hj).1
                have hej : (bad l).1 j = 0 := by
                  simp only [bad, badExp, Finsupp.add_apply, Finsupp.single_apply,
                    Ne.symm hjp, Ne.symm hjl, ↓reduceIte, add_zero]
                rw [hej, pow_zero]
              · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hlp, Finset.mem_univ l⟩) hnot
            rw [hep, hwp, hprod]; ring
        rw [hBsum] at h0
        have htail_mem : ∑ l ∈ Finset.univ.erase p,
            c (bad l) * (((d - 1 : ℕ) : ℂ) * w l) ∈ A :=
          A.sum_mem fun l hl =>
            A.mul_mem (hne_mem l (Finset.mem_erase.mp hl).1)
              (A.mul_mem (by simpa using (algebraMap ℚ A ((d - 1 : ℕ) : ℚ)).2) (hw_mem l))
        have hd_mul : (d : ℂ) * c (bad p) ∈ A := by
          have : (d : ℂ) * c (bad p) =
              -(∑ l ∈ Finset.univ.erase p, c (bad l) * (((d - 1 : ℕ) : ℂ) * w l) +
                ∑ e ∈ Finset.univ.filter (fun e => e ∉ B),
                  c e * ((e.1 p : ℂ) * w p ^ (e.1 p - 1) * ∏ j ∈ Finset.univ.erase p, w j ^ e.1 j)) := by
            linear_combination h0
          rw [this]
          exact A.neg_mem (A.add_mem htail_mem hother_mem)
        have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hd_inv : (d : ℂ)⁻¹ ∈ A := by
          have : (d : ℂ)⁻¹ = algebraMap ℚ ℂ ((d : ℚ)⁻¹) := by simp
          rw [this]; exact A.algebraMap_mem _
        have : c (bad p) = (d : ℂ)⁻¹ * ((d : ℂ) * c (bad p)) := by field_simp [hd_ne]
        rw [this]
        exact A.mul_mem hd_inv hd_mul
      · exact hne_mem i hip
    exact not_mem_adjoin_of_algIndep c hc B params hp_card hbad_mem_A
  have hnolines : ∀ u v : Fin 4 → ℂ, LinearIndependent ℂ ![u, v] →
      ∃ s t : ℂ, MvPolynomial.eval (s • u + t • v) F ≠ 0 := by
    intro u v hli
    by_contra hvan_uv
    push Not at hvan_uv
    rcases two_pivots hli with ⟨i, j, u', v', hij, hui, huj, hvi, hvj, hspan⟩
    have hvan : ∀ s t : ℂ, MvPolynomial.eval (s • u' + t • v') F = 0 := fun s t => by
      rcases hspan s t with ⟨s', t', heq⟩
      rw [heq]; exact hvan_uv s' t'
    let badExp : Fin (d + 1) → Fin 4 →₀ ℕ := fun k =>
      Finsupp.single i (d - k.1) + Finsupp.single j k.1
    have hbad_mem : ∀ k : Fin (d + 1), badExp k ∈ degSet d := fun k => by
      rw [mem_degSet_iff]
      have hsum : ∑ l : Fin 4, badExp k l = d := by
        simp only [badExp, Finsupp.add_apply, Finset.sum_add_distrib,
          Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        omega
      simpa [Fin.sum_univ_four] using hsum
    let bad : Fin (d + 1) → degSet d := fun k => ⟨badExp k, hbad_mem k⟩
    have hbad_inj : Function.Injective bad := by
      intro k1 k2 h
      have heq := congr_arg (fun e : degSet d => e.1 j) h
      simp [bad, badExp, Finsupp.add_apply, hij] at heq
      exact Fin.ext heq
    let B : Finset (degSet d) := Finset.univ.image bad
    have hB_card : B.card = d + 1 := by
      rw [Finset.card_image_of_injective _ hbad_inj, Finset.card_fin]
    let rest : Finset (Fin 4) := (Finset.univ.erase i).erase j
    have hrest_card : rest.card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    let params : Finset ℂ := rest.image u' ∪ rest.image v'
    have hp_card : params.card < B.card := by
      have h1 : params.card ≤ (rest.image u').card + (rest.image v').card :=
        Finset.card_union_le _ _
      have h2 : (rest.image u').card ≤ rest.card := Finset.card_image_le
      have h3 : (rest.image v').card ≤ rest.card := Finset.card_image_le
      omega
    let A : Subalgebra ℚ ℂ := Algebra.adjoin ℚ ((c '' ((Bᶜ : Finset (degSet d)) : Set (degSet d))) ∪ (params : Set ℂ))
    have hu'_mem : ∀ l : Fin 4, u' l ∈ A := fun l => by
      by_cases hli' : l = i
      · subst hli'; rw [hui]; exact A.one_mem
      · by_cases hlj' : l = j
        · subst hlj'; rw [huj]; exact A.zero_mem
        · exact Algebra.subset_adjoin (Or.inr (Finset.mem_coe.mpr
            (Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨l, Finset.mem_erase.mpr ⟨hlj', Finset.mem_erase.mpr ⟨hli', Finset.mem_univ l⟩⟩, rfl⟩))))
    have hv'_mem : ∀ l : Fin 4, v' l ∈ A := fun l => by
      by_cases hli' : l = i
      · subst hli'; rw [hvi]; exact A.zero_mem
      · by_cases hlj' : l = j
        · subst hlj'; rw [hvj]; exact A.one_mem
        · exact Algebra.subset_adjoin (Or.inr (Finset.mem_coe.mpr
            (Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨l, Finset.mem_erase.mpr ⟨hlj', Finset.mem_erase.mpr ⟨hli', Finset.mem_univ l⟩⟩, rfl⟩))))
    have hcoeff_mem_A : ∀ (p : Polynomial ℂ), (∀ m, p.coeff m ∈ A) → ∀ m, p.coeff m ∈ A :=
      fun _ h => h
    have hpoly_coeff_A : ∀ (p q : Polynomial ℂ),
        (∀ m, p.coeff m ∈ A) → (∀ m, q.coeff m ∈ A) → ∀ m, (p * q).coeff m ∈ A := by
      intro p q hp hq m
      rw [Polynomial.coeff_mul]
      exact A.sum_mem fun ab _ => A.mul_mem (hp ab.1) (hq ab.2)
    have hpow_coeff_A : ∀ (p : Polynomial ℂ) (r : ℕ),
        (∀ m, p.coeff m ∈ A) → ∀ m, (p ^ r).coeff m ∈ A := by
      intro p r hp
      induction r with
      | zero =>
        intro m; simp only [pow_zero, Polynomial.coeff_one]
        split_ifs <;> [exact A.one_mem; exact A.zero_mem]
      | succ s ih =>
        rw [pow_succ]; exact hpoly_coeff_A _ _ ih hp
    have hlin_coeff_A : ∀ l : Fin 4,
        ∀ m, (Polynomial.C (u' l) + Polynomial.C (v' l) * Polynomial.X).coeff m ∈ A := by
      intro l m
      rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      refine A.add_mem ?_ (A.mul_mem (hv'_mem l) ?_)
      · split_ifs <;> [exact hu'_mem l; exact A.zero_mem]
      · split_ifs <;> [exact A.one_mem; exact A.zero_mem]
    have hprod_coeff_A : ∀ (e : Fin 4 →₀ ℕ) (S : Finset (Fin 4)),
        ∀ m, (∏ l ∈ S, (Polynomial.C (u' l) + Polynomial.C (v' l) * Polynomial.X) ^ e l).coeff m ∈ A := by
      intro e S
      classical
      induction S using Finset.induction_on with
      | empty =>
        intro m; simp only [Finset.prod_empty, Polynomial.coeff_one]
        split_ifs <;> [exact A.one_mem; exact A.zero_mem]
      | @insert a T ha ih =>
        rw [Finset.prod_insert ha]
        exact hpoly_coeff_A _ _ (hpow_coeff_A _ _ (hlin_coeff_A a)) ih
    have hbad_mem_A : ∀ b ∈ B, c b ∈ A := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨k, _, rfl⟩
      have h0 := prod_eval_line d c i j hij u' v' hui huj hvi hvj hvan k
      change Polynomial.coeff (MvPolynomial.eval₂Hom Polynomial.C (fun l : Fin 4 => Polynomial.C (u' l) + Polynomial.C (v' l) * Polynomial.X) (∑ e : degSet d, MvPolynomial.monomial e.1 (c e))) k.1 = 0 at h0
      rw [map_sum, Polynomial.finsetSum_coeff] at h0
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ B)] at h0
      change ∑ e ∈ Finset.univ.filter (· ∈ B),
          (MvPolynomial.eval₂ Polynomial.C
            (fun l : Fin 4 => Polynomial.C (u' l) + Polynomial.C (v' l) * Polynomial.X)
            (MvPolynomial.monomial e.1 (c e))).coeff k.1 +
        ∑ e ∈ Finset.univ.filter (fun e => e ∉ B),
          (MvPolynomial.eval₂ Polynomial.C
            (fun l : Fin 4 => Polynomial.C (u' l) + Polynomial.C (v' l) * Polynomial.X)
            (MvPolynomial.monomial e.1 (c e))).coeff k.1 = 0 at h0
      have hother_mem : ∑ e ∈ Finset.univ.filter (fun e => e ∉ B),
          (MvPolynomial.eval₂ Polynomial.C
            (fun l : Fin 4 => Polynomial.C (u' l) + Polynomial.C (v' l) * Polynomial.X)
            (MvPolynomial.monomial e.1 (c e))).coeff k.1 ∈ A := by
        refine A.sum_mem fun e he => ?_
        have hnotB : e ∉ B := (Finset.mem_filter.mp he).2
        have hce : c e ∈ A :=
          Algebra.subset_adjoin (Or.inl ⟨e, Finset.mem_coe.mpr (Finset.mem_compl.mpr hnotB), rfl⟩)
        rw [MvPolynomial.eval₂_monomial, Polynomial.coeff_C_mul]
        refine A.mul_mem hce ?_
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        exact hprod_coeff_A e.1 Finset.univ k.1
      have hBsum : ∑ e ∈ Finset.univ.filter (· ∈ B),
          (MvPolynomial.eval₂ Polynomial.C
            (fun l : Fin 4 => Polynomial.C (u' l) + Polynomial.C (v' l) * Polynomial.X)
            (MvPolynomial.monomial e.1 (c e))).coeff k.1 = c (bad k) := by
        have hfB : Finset.univ.filter (· ∈ B) = B := by ext e; simp
        rw [hfB, Finset.sum_image (fun a _ b _ h => hbad_inj h)]
        have heval_bad : ∀ r : Fin (d + 1),
            MvPolynomial.eval₂ Polynomial.C
              (fun l : Fin 4 => Polynomial.C (u' l) + Polynomial.C (v' l) * Polynomial.X)
              (MvPolynomial.monomial (bad r).1 (c (bad r))) =
            Polynomial.C (c (bad r)) * Polynomial.X ^ r.1 := by
          intro r
          rw [MvPolynomial.eval₂_monomial]
          congr 1
          rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          have hrest1 : ∏ l ∈ Finset.univ.erase j,
              (Polynomial.C (u' l) + Polynomial.C (v' l) * Polynomial.X) ^ (bad r).1 l = 1 := by
            refine Finset.prod_eq_one fun l hl => ?_
            have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
            by_cases hli' : l = i
            · subst hli'; simp [hui, hvi]
            · have hel : (bad r).1 l = 0 := by
                simp only [bad, badExp, Finsupp.add_apply, Finsupp.single_apply,
                  Ne.symm hli', Ne.symm hlj, ↓reduceIte, add_zero]
              rw [hel, pow_zero]
          have hxj : (bad r).1 j = r.1 := by
            simp only [bad, badExp, Finsupp.add_apply, Finsupp.single_apply,
              hij, ↓reduceIte, zero_add]
          rw [hrest1, mul_one, hxj, huj, hvj]; simp
        rw [Finset.sum_eq_single k]
        · rw [heval_bad k, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
        · intro r _ hrk
          rw [heval_bad r, Polynomial.coeff_C_mul_X_pow, if_neg (fun h => hrk (Fin.ext h.symm))]
        · intro hnot; exact absurd (Finset.mem_univ k) hnot
      rw [hBsum] at h0
      have : c (bad k) = -(∑ e ∈ Finset.univ.filter (fun e => e ∉ B),
          (MvPolynomial.eval₂ Polynomial.C
            (fun l : Fin 4 => Polynomial.C (u' l) + Polynomial.C (v' l) * Polynomial.X)
            (MvPolynomial.monomial e.1 (c e))).coeff k.1) :=
        eq_neg_of_add_eq_zero_left h0
      rw [this]
      exact A.neg_mem hother_mem
    exact not_mem_adjoin_of_algIndep c hc B params hp_card hbad_mem_A
  exact ⟨F, hFne, hFhom, hsmooth, hnolines⟩

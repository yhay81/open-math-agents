import OMAStatements.S_mo_334338
import Mathlib

open OMA.S_mo_334338 MvPolynomial

private lemma exists_common_zero_of_lt {k : Type} [Field k] [IsAlgClosed k]
    {m N : ℕ} (hmN : m < N) (G : Fin m → MvPolynomial (Fin N) k)
    (h0 : ∀ j : Fin m, constantCoeff (G j) = 0) :
    ∃ a : Fin N → k, a ≠ 0 ∧ ∀ j : Fin m, MvPolynomial.eval a (G j) = 0 := by
  let I : Ideal (MvPolynomial (Fin N) k) := Ideal.span (Set.range G)
  let m0 : Ideal (MvPolynomial (Fin N) k) := RingHom.ker (constantCoeff : MvPolynomial (Fin N) k →+* k)
  have hm0_max : m0.IsMaximal := by
    refine RingHom.ker_isMaximal_of_surjective constantCoeff fun c => ⟨C c, by simp⟩
  have hIm0 : I ≤ m0 := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact h0 j
  obtain ⟨P, hP_min, hPm0⟩ := Ideal.exists_minimalPrimes_le hIm0
  haveI : P.IsPrime := hP_min.1.1
  have hP_ht : P.height ≤ (m : ℕ∞) := by
    classical
    have hI_eq : I = Ideal.span ((Finset.univ.image G : Finset _) : Set _) := by
      simp [I, Finset.coe_image]
    have hP_min' : P ∈ (Ideal.span ((Finset.univ.image G : Finset _) : Set _)).minimalPrimes := by
      rwa [← hI_eq]
    calc P.height ≤ ((Finset.univ.image G).card : ℕ∞) :=
          Ideal.height_le_card_of_mem_minimalPrimes_span_finset hP_min'
      _ ≤ (m : ℕ∞) := by
          exact_mod_cast (Finset.card_image_le.trans (by simp))
  -- Strict chain of prime ideals p_i = ker (set X_j = 0 for j < i)
  let ev : Fin (N + 1) → (MvPolynomial (Fin N) k →+* MvPolynomial (Fin N) k) := fun i =>
    MvPolynomial.eval₂Hom C (fun j : Fin N => if j.1 < i.1 then 0 else X j)
  let p : Fin (N + 1) → PrimeSpectrum (MvPolynomial (Fin N) k) := fun i =>
    ⟨RingHom.ker (ev i), RingHom.ker_isPrime (ev i)⟩
  have hp_mono : StrictMono p := by
    intro i i' hii'
    refine lt_of_le_of_ne ?_ ?_
    · intro f hf
      change ev i' f = 0
      change ev i f = 0 at hf
      have hcomp : ev i' = (ev i').comp (ev i) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [ev]
        · intro j
          simp only [ev, RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
          by_cases h1 : j.1 < i'.1
          · by_cases h2 : j.1 < i.1 <;> simp [h1, h2]
          · have h2 : ¬ j.1 < i.1 := fun h => h1 (lt_trans h hii')
            simp [h1, h2]
      rw [hcomp, RingHom.comp_apply, hf, map_zero]
    · intro heq
      have hmem : (X ⟨i.1, lt_of_lt_of_le hii' (Nat.le_of_lt_succ i'.2)⟩ : MvPolynomial (Fin N) k) ∈ (p i').asIdeal := by
        change ev i' _ = 0
        simp [ev, show i.1 < i'.1 from hii']
      rw [← heq] at hmem
      change ev i _ = 0 at hmem
      simp only [ev, MvPolynomial.eval₂Hom_X', lt_irrefl, ↓reduceIte] at hmem
      exact MvPolynomial.X_ne_zero _ hmem
  have hpN_eq : (p (Fin.last N)).asIdeal = m0 := by
    ext f
    change ev (Fin.last N) f = 0 ↔ constantCoeff f = 0
    have heq : ev (Fin.last N) f = C (constantCoeff f) := by
      have h1 : ∀ j : Fin N, (if j.1 < N then (0 : MvPolynomial (Fin N) k) else X j) = 0 :=
        fun j => if_pos j.2
      simp only [ev, Fin.val_last, h1]
      change MvPolynomial.eval₂ C 0 f = C (constantCoeff f)
      rw [MvPolynomial.eval₂_zero_apply]
    rw [heq, MvPolynomial.C_eq_zero]
  have hm0_ht : (N : ℕ∞) ≤ m0.height := by
    rw [← hpN_eq]
    have hstep : ∀ i : Fin (N + 1), (i.1 : ℕ∞) ≤ (p i).asIdeal.height := by
      intro i
      induction i using Fin.induction with
      | zero => simp
      | succ k ih =>
        haveI := (p k.castSucc).isPrime
        haveI := (p k.succ).isPrime
        have hlt : (p k.castSucc).asIdeal < (p k.succ).asIdeal := hp_mono k.castSucc_lt_succ
        have h1 : (p k.castSucc).asIdeal.height + 1 ≤ (p k.succ).asIdeal.height :=
          Ideal.height_add_one_le_of_lt_of_isPrime hlt
        calc ((k.succ.1 : ℕ) : ℕ∞) = (k.1 : ℕ∞) + 1 := by simp
          _ ≤ (p k.castSucc).asIdeal.height + 1 := by gcongr; exact ih
          _ ≤ (p k.succ).asIdeal.height := h1
    simpa using hstep (Fin.last N)
  have hnot_le : ¬ m0 ≤ P := fun hle => by
    have h1 : m0.height ≤ P.height := by
      have heq : P = m0 := le_antisymm hPm0 hle
      rw [heq]
    have : (N : ℕ∞) ≤ (m : ℕ∞) := hm0_ht.trans (h1.trans hP_ht)
    have : N ≤ m := by exact_mod_cast this
    omega
  haveI : IsJacobsonRing (MvPolynomial (Fin N) k) := isJacobsonRing_of_finiteType (A := k)
  have hjac : P.jacobson = P := by
    rw [← Ideal.radical_eq_jacobson P, Ideal.IsPrime.radical inferInstance]
  have hex_max : ∃ M : Ideal (MvPolynomial (Fin N) k), M.IsMaximal ∧ P ≤ M ∧ M ≠ m0 := by
    by_contra hall
    push Not at hall
    have hle : m0 ≤ P.jacobson := by
      refine le_sInf ?_
      intro M ⟨hPM, hMmax⟩
      rw [hall M hMmax hPM]
    rw [hjac] at hle
    exact hnot_le hle
  obtain ⟨M, hMmax, hPM, hMne⟩ := hex_max
  obtain ⟨a, ha⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mp hMmax
  refine ⟨a, ?_, ?_⟩
  · intro ha0
    apply hMne
    rw [ha, ha0]
    ext f
    simp [m0, MvPolynomial.mem_vanishingIdeal_singleton_iff, MvPolynomial.eval_zero]
  · intro j
    have hmem : G j ∈ M := hPM (hP_min.1.2 (Ideal.subset_span ⟨j, rfl⟩))
    rw [ha, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hmem
    exact hmem

private lemma exists_poly_sol {k : Type} [Field k] [IsAlgClosed k]
    {n d : ℕ} (F0 : MvPolynomial (Fin n) (Polynomial k)) (hd_hom : F0.IsHomogeneous d)
    (hd_pos : 0 < d) (hdn : d < n) :
    ∃ s : Fin n → Polynomial k, s ≠ 0 ∧ MvPolynomial.eval s F0 = 0 := by
  let M : ℕ := F0.support.sup fun m => (F0.coeff m).natDegree
  let r : ℕ := M
  have hlt : M + d * r + 1 < n * (r + 1) := by nlinarith
  let N := n * (r + 1)
  let eqv : Fin n × Fin (r + 1) ≃ Fin N := finProdFinEquiv
  let sub : Fin n → Polynomial (MvPolynomial (Fin N) k) := fun i =>
    ∑ j : Fin (r + 1), Polynomial.C (X (eqv (i, j))) * Polynomial.X ^ j.1
  let liftP : Polynomial k →+* Polynomial (MvPolynomial (Fin N) k) := Polynomial.mapRingHom MvPolynomial.C
  let H' : Polynomial (MvPolynomial (Fin N) k) := MvPolynomial.eval₂ liftP sub F0
  have hH'_deg : H'.natDegree ≤ M + d * r := by
    change (∑ m ∈ F0.support, liftP (F0.coeff m) * m.prod fun i e => sub i ^ e).natDegree ≤ M + d * r
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    refine (Polynomial.natDegree_mul_le).trans ?_
    have hc : (liftP (F0.coeff m)).natDegree ≤ M :=
      Polynomial.natDegree_map_le.trans (Finset.le_sup (f := fun m => (F0.coeff m).natDegree) hm)
    have hsub_deg : ∀ i : Fin n, (sub i).natDegree ≤ r := fun i =>
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ j.2)
    have hp : (m.prod fun i e => sub i ^ e).natDegree ≤ d * r := by
      have hsum : (m.sum fun _ e => e) = d := by
        have := hd_hom (MvPolynomial.mem_support_iff.mp hm)
        rw [Finsupp.weight_apply] at this; simpa using this
      calc (m.prod fun i e => sub i ^ e).natDegree
          ≤ ∑ i ∈ m.support, (sub i ^ m i).natDegree := Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ i ∈ m.support, m i * (sub i).natDegree := Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le
        _ ≤ ∑ i ∈ m.support, m i * r := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hsub_deg i)
        _ = (m.sum fun _ e => e) * r := by rw [← Finset.sum_mul]; rfl
        _ = d * r := by rw [hsum]
    omega
  let G : Fin (M + d * r + 1) → MvPolynomial (Fin N) k := fun t => H'.coeff t.1
  have hG0 : ∀ t : Fin (M + d * r + 1), constantCoeff (G t) = 0 := by
    intro t
    have hev : Polynomial.map constantCoeff H' = 0 := by
      change (Polynomial.mapRingHom constantCoeff) (MvPolynomial.eval₂ liftP sub F0) = 0
      rw [MvPolynomial.hom_eval₂]
      have hsub0 : (fun i => Polynomial.mapRingHom constantCoeff (sub i)) = 0 := by
        funext i; simp [sub, Polynomial.map_sum]
      rw [hsub0]
      change MvPolynomial.eval₂ _ 0 F0 = 0
      rw [MvPolynomial.eval₂_eq']
      refine Finset.sum_eq_zero fun m hm => ?_
      have hsum : (m.sum fun _ e => e) = d := by
        have := hd_hom (MvPolynomial.mem_support_iff.mp hm)
        rw [Finsupp.weight_apply] at this; simpa using this
      have hm_ne : m ≠ 0 := fun h0 => by subst h0; simp at hsum; omega
      obtain ⟨i, hi⟩ : ∃ i ∈ m.support, 0 < m i := by
        obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm_ne
        exact ⟨i, hi, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)⟩
      have hprod0 : (∏ j : Fin n, (0 : Fin n → Polynomial k) j ^ m j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi.2.ne')
      rw [hprod0, mul_zero]
    have := congrArg (fun P : Polynomial k => P.coeff t.1) hev
    simpa [G, Polynomial.coeff_map] using this
  obtain ⟨a, ha_ne, ha_zero⟩ := exists_common_zero_of_lt hlt G hG0
  let s : Fin n → Polynomial k := fun i =>
    ∑ j : Fin (r + 1), Polynomial.C (a (eqv (i, j))) * Polynomial.X ^ j.1
  have hs_ne : s ≠ 0 := by
    intro h0; apply ha_ne; funext idx
    obtain ⟨⟨i, j⟩, rfl⟩ := eqv.surjective idx
    have := congrArg (fun P : Polynomial k => P.coeff j.1) (congrFun h0 i)
    simp only [s, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single j] at this
    · simpa using this
    · intro j' _ hne; simp [show j.1 ≠ j'.1 from fun h => hne (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hs_eval : MvPolynomial.eval s F0 = 0 := by
    have hev_eq : MvPolynomial.eval s F0 = Polynomial.map (MvPolynomial.eval a) H' := by
      change MvPolynomial.eval₂ (RingHom.id _) s F0 =
        (Polynomial.mapRingHom (MvPolynomial.eval a)) (MvPolynomial.eval₂ liftP sub F0)
      rw [MvPolynomial.hom_eval₂]
      have h1 : (Polynomial.mapRingHom (MvPolynomial.eval a)).comp liftP = RingHom.id (Polynomial k) := by
        apply RingHom.ext; intro p; ext t; simp [liftP]
      have h2 : (fun i => Polynomial.mapRingHom (MvPolynomial.eval a) (sub i)) = s := by
        funext i; simp [sub, s, Polynomial.map_sum]
      rw [h1, h2]
    rw [hev_eq]
    ext t
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases ht : t < M + d * r + 1
    · exact ha_zero ⟨t, ht⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  exact ⟨s, hs_ne, hs_eval⟩

private lemma eval_smul_hom {R : Type} [CommRing R] {n d : ℕ}
    (F : MvPolynomial (Fin n) R) (hF : F.IsHomogeneous d) (g : R) (s : Fin n → R) :
    MvPolynomial.eval (fun i => g * s i) F = g ^ d * MvPolynomial.eval s F := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hsum : (∑ i : Fin n, m i) = d := by
    have := hF (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    simpa using this
  have hprod : (∏ i : Fin n, (g * s i) ^ m i) = g ^ d * ∏ i : Fin n, s i ^ m i := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  rw [hprod]; ring

theorem OMA.solution : type_of% @OMA.S_mo_334338.main := by
  intro k _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Tsen over RatFunc k
    intro n d F hF hd_pos hdn
    let D : Polynomial k := ∏ m ∈ F.support, (F.coeff m).denom
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => RatFunc.denom_ne_zero _
    let F0 : MvPolynomial (Fin n) (Polynomial k) :=
      ∑ m ∈ F.support, MvPolynomial.monomial m
        ((F.coeff m).num * ∏ m' ∈ F.support.erase m, (F.coeff m').denom)
    have hF0_hom : F0.IsHomogeneous d := by
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
      refine MvPolynomial.isHomogeneous_monomial _ ?_
      rw [Finsupp.degree_eq_weight_one]
      exact hF (MvPolynomial.mem_support_iff.mp hm)
    have hF0_map : MvPolynomial.map (algebraMap (Polynomial k) (RatFunc k)) F0 =
        C (algebraMap (Polynomial k) (RatFunc k) D) * F := by
      ext m
      simp only [F0, map_sum, MvPolynomial.map_monomial, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_C_mul]
      by_cases hm : m ∈ F.support
      · rw [Finset.sum_eq_single m]
        · simp only [↓reduceIte, map_mul, map_prod]
          have hD_split : D = (F.coeff m).denom * ∏ m' ∈ F.support.erase m, (F.coeff m').denom :=
            (Finset.mul_prod_erase F.support _ hm).symm
          have hden0 : algebraMap (Polynomial k) (RatFunc k) (F.coeff m).denom ≠ 0 := fun h0 =>
            RatFunc.denom_ne_zero _ (IsFractionRing.injective (Polynomial k) (RatFunc k) (by rwa [map_zero]))
          have hnd : algebraMap (Polynomial k) (RatFunc k) (F.coeff m).num =
              algebraMap (Polynomial k) (RatFunc k) (F.coeff m).denom * F.coeff m := by
            have := RatFunc.num_div_denom (F.coeff m)
            rw [div_eq_iff hden0] at this
            rw [this, mul_comm]
          rw [hD_split, map_mul, map_prod, hnd]; ring
        · intro m' _ hne; rw [if_neg hne]
        · intro h; exact absurd hm h
      · rw [Finset.sum_eq_zero fun m' hm' => if_neg (fun (h : m' = m) => hm (h ▸ hm'))]
        rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]
    obtain ⟨s, hs_ne, hs_eval⟩ := exists_poly_sol F0 hF0_hom hd_pos hdn
    let x : Fin n → RatFunc k := fun i => algebraMap (Polynomial k) (RatFunc k) (s i)
    refine ⟨x, ?_, ?_⟩
    · intro hx0; apply hs_ne; funext i
      exact IsFractionRing.injective (Polynomial k) (RatFunc k) (by simpa [x] using congrFun hx0 i)
    · have hmap := congrArg (algebraMap (Polynomial k) (RatFunc k)) hs_eval
      rw [map_zero] at hmap
      have hev : MvPolynomial.eval x (MvPolynomial.map (algebraMap (Polynomial k) (RatFunc k)) F0) = 0 := by
        rw [MvPolynomial.eval_map]
        have hcomp : MvPolynomial.eval₂ (algebraMap (Polynomial k) (RatFunc k)) x F0 =
            algebraMap (Polynomial k) (RatFunc k) (MvPolynomial.eval s F0) := by
          change _ = algebraMap (Polynomial k) (RatFunc k) (MvPolynomial.eval₂ (RingHom.id _) s F0)
          rw [MvPolynomial.hom_eval₂]; rfl
        rw [hcomp, hmap]
      rw [hF0_map, map_mul, MvPolynomial.eval_C] at hev
      have hDa_ne : algebraMap (Polynomial k) (RatFunc k) D ≠ 0 := fun h0 =>
        hD_ne (IsFractionRing.injective (Polynomial k) (RatFunc k) (by rwa [map_zero]))
      exact (mul_eq_zero.mp hev).resolve_left hDa_ne
  · -- (2) Section over A^1
    intro n d F hF hd_pos hdn
    classical
    obtain ⟨s, hs_ne, hs_eval⟩ := exists_poly_sol F hF hd_pos hdn
    let g : Polynomial k := Finset.univ.gcd s
    have hg_ne : g ≠ 0 := by
      intro hg0
      apply hs_ne; funext i
      exact zero_dvd_iff.mp (hg0 ▸ Finset.gcd_dvd (Finset.mem_univ i))
    let s' : Fin n → Polynomial k := fun i => s i / g
    have hs_eq : ∀ i : Fin n, s i = g * s' i := fun i =>
      (EuclideanDomain.mul_div_cancel' hg_ne (Finset.gcd_dvd (Finset.mem_univ i))).symm
    have hs'_eval : MvPolynomial.eval s' F = 0 := by
      have hfun : s = fun i => g * s' i := funext hs_eq
      rw [hfun, eval_smul_hom F hF g s'] at hs_eval
      exact (mul_eq_zero.mp hs_eval).resolve_left (pow_ne_zero d hg_ne)
    refine ⟨s', hs'_eval, fun t => ⟨?_, ?_⟩⟩
    · intro hzero
      have hlin_dvd : ∀ i : Fin n, (Polynomial.X - Polynomial.C t) ∣ s' i := fun i =>
        Polynomial.dvd_iff_isRoot.mpr (congrFun hzero i)
      have hg_dvd : g * (Polynomial.X - Polynomial.C t) ∣ g :=
        Finset.dvd_gcd fun i _ => by
          rw [hs_eq i]; exact mul_dvd_mul_left g (hlin_dvd i)
      have hle := Polynomial.natDegree_le_of_dvd hg_dvd hg_ne
      rw [Polynomial.natDegree_mul hg_ne (Polynomial.X_sub_C_ne_zero t),
        Polynomial.natDegree_X_sub_C] at hle
      omega
    · have h1 := congrArg (Polynomial.evalRingHom t) hs'_eval
      rw [map_zero] at h1
      rw [MvPolynomial.eval_map]
      change MvPolynomial.eval₂ (Polynomial.evalRingHom t) (fun i => Polynomial.evalRingHom t (s' i)) F = 0
      have h2 := MvPolynomial.hom_eval₂ F (RingHom.id (Polynomial k)) (Polynomial.evalRingHom t) s'
      rw [RingHom.comp_id] at h2
      rw [← h2]; exact h1
  · -- (3a) twist homogeneous of degree 2
    unfold twist
    have h1 : (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) (Polynomial k)).IsHomogeneous 2 := by
      simpa using (MvPolynomial.isHomogeneous_X (Polynomial k) (0 : Fin 2)).pow 2
    have h2 : (C (Polynomial.X : Polynomial k) * X (1 : Fin 2) ^ 2).IsHomogeneous 2 := by
      have := (MvPolynomial.isHomogeneous_C (Fin 2) (Polynomial.X : Polynomial k)).mul
        ((MvPolynomial.isHomogeneous_X (Polynomial k) (1 : Fin 2)).pow 2)
      simpa using this
    exact h1.sub h2
  · -- (3b) every closed fibre has a nontrivial zero
    intro t
    have hdeg : (Polynomial.X ^ 2 - Polynomial.C t : Polynomial k).degree ≠ 0 := by
      have hnd : (Polynomial.X ^ 2 - Polynomial.C t : Polynomial k).natDegree = 2 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · simp
        · simp
      rw [Polynomial.degree_eq_natDegree (fun h0 => by simp [h0] at hnd)]; simp [hnd]
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
    have hr_sq : r ^ 2 = t := sub_eq_zero.mp (by simpa using hr)
    refine ⟨![r, 1], fun h0 => one_ne_zero (show (1 : k) = 0 by simpa using congrFun h0 1), ?_⟩
    simp [twist, hr_sq]
  · -- (3c) generic fibre has no nontrivial zero over RatFunc k
    intro x hx
    have hsq : x 0 ^ 2 = (RatFunc.X : RatFunc k) * x 1 ^ 2 := by
      simp [twist, RatFunc.algebraMap_X] at hx
      exact sub_eq_zero.mp hx
    have hx1 : x 1 = 0 := by
      by_contra h1
      let r : RatFunc k := x 0 / x 1
      have hr_sq : r ^ 2 = RatFunc.X := by
        dsimp [r]; rw [div_pow, hsq, mul_div_cancel_right₀ _ (pow_ne_zero 2 h1)]
      have hden_a0 : algebraMap (Polynomial k) (RatFunc k) r.denom ≠ 0 := fun h0 =>
        RatFunc.denom_ne_zero r (IsFractionRing.injective (Polynomial k) (RatFunc k) (by rwa [map_zero]))
      have hr0 : r = algebraMap (Polynomial k) (RatFunc k) r.num /
          algebraMap (Polynomial k) (RatFunc k) r.denom := (RatFunc.num_div_denom r).symm
      rw [hr0, div_pow, div_eq_iff (pow_ne_zero 2 hden_a0)] at hr_sq
      have hnum : r.num ^ 2 = Polynomial.X * r.denom ^ 2 :=
        IsFractionRing.injective (Polynomial k) (RatFunc k) (by
          simpa [map_pow, map_mul, RatFunc.algebraMap_X] using hr_sq)
      have hdeg := congrArg Polynomial.natDegree hnum
      rw [Polynomial.natDegree_pow,
        Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 (RatFunc.denom_ne_zero r)),
        Polynomial.natDegree_X, Polynomial.natDegree_pow] at hdeg
      omega
    have hx0 : x 0 = 0 := eq_zero_of_pow_eq_zero (by rw [hsq, hx1, zero_pow (by decide), mul_zero])
    funext i; fin_cases i <;> assumption
  · -- (3d) generic fibre has a nontrivial zero over AlgebraicClosure (RatFunc k)
    let K := AlgebraicClosure (RatFunc k)
    let t : K := algebraMap (RatFunc k) K RatFunc.X
    have hdeg : (Polynomial.X ^ 2 - Polynomial.C t : Polynomial K).degree ≠ 0 := by
      have hnd : (Polynomial.X ^ 2 - Polynomial.C t : Polynomial K).natDegree = 2 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
      rw [Polynomial.degree_eq_natDegree (fun h0 => by simp [h0] at hnd)]; simp [hnd]
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
    have hr_sq : r ^ 2 = t := sub_eq_zero.mp (by simpa using hr)
    refine ⟨![r, 1], fun h0 => one_ne_zero (show (1 : K) = 0 by simpa using congrFun h0 1), ?_⟩
    simp [twist, RatFunc.algebraMap_X, t, hr_sq, K]

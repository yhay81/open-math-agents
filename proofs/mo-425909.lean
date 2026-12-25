import OMAStatements.S_mo_425909
import Mathlib

open OMA.S_mo_425909

namespace OMA.P_mo_425909

universe v

private lemma dualX_sq {K : Type v} [Field K] : dualX K * dualX K = 0 := by
  change Ideal.Quotient.mk _ (Polynomial.X * Polynomial.X) = 0
  rw [← sq, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

private lemma dualNum_decomp {K : Type v} [Field K] (r : DualNum K) :
    ∃ a b : K, r = algebraMap K (DualNum K) a + algebraMap K (DualNum K) b * dualX K := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  refine ⟨p.coeff 0, p.coeff 1, ?_⟩
  change Ideal.Quotient.mk _ p =
    Ideal.Quotient.mk _ (Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X)
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine Polynomial.X_pow_dvd_iff.mpr (fun d hd => ?_)
  interval_cases d <;> simp

private lemma dualNum_unique {K : Type v} [Field K] {a b : K}
    (h : algebraMap K (DualNum K) a + algebraMap K (DualNum K) b * dualX K = 0) :
    a = 0 ∧ b = 0 := by
  change Ideal.Quotient.mk _ (Polynomial.C a + Polynomial.C b * Polynomial.X) = 0 at h
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  exact ⟨by simpa using Polynomial.X_pow_dvd_iff.mp h 0 (by norm_num),
         by simpa using Polynomial.X_pow_dvd_iff.mp h 1 (by norm_num)⟩

private noncomputable def dualNumEquivProd (K : Type v) [Field K] :
    DualNum K ≃ₗ[K] (Fin 2 → K) := by
  let bwd : (Fin 2 → K) →ₗ[K] DualNum K :=
    { toFun := fun v => algebraMap K (DualNum K) (v 0) + algebraMap K (DualNum K) (v 1) * dualX K
      map_add' := fun u v => by simp [map_add]; ring
      map_smul' := fun c v => by
        change algebraMap K (DualNum K) (c * v 0) + algebraMap K (DualNum K) (c * v 1) * dualX K =
          c • (algebraMap K (DualNum K) (v 0) + algebraMap K (DualNum K) (v 1) * dualX K)
        have hsmul : ∀ x : DualNum K, c • x = algebraMap K (DualNum K) c * x := fun x => by
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Ideal.Quotient.mk _ (c • p) = Ideal.Quotient.mk _ (Polynomial.C c * p)
          rw [Polynomial.smul_eq_C_mul]
        rw [hsmul, map_mul, map_mul]; ring }
  refine (LinearEquiv.ofBijective bwd ⟨?_, ?_⟩).symm
  · intro u v h
    have hsub : bwd (u - v) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨h0, h1⟩ := dualNum_unique hsub
    ext i; fin_cases i
    · exact sub_eq_zero.mp h0
    · exact sub_eq_zero.mp h1
  · intro r
    obtain ⟨a, b, rfl⟩ := dualNum_decomp r
    exact ⟨![a, b], rfl⟩

private lemma finrank_dualNum (K : Type v) [Field K] :
    Module.finrank K (DualNum K) = 2 := by
  rw [(dualNumEquivProd K).finrank_eq, Module.finrank_fin_fun]

private lemma dualResMod_exact (K : Type v) [Field K] :
    Function.Exact (LinearMap.mulLeft (DualNum K) (dualX K))
      (LinearMap.mulLeft (DualNum K) (dualX K)) ∧
    Function.Exact (LinearMap.mulLeft (DualNum K) (dualX K))
      (Ideal.span ({dualX K} : Set (DualNum K))).mkQ := by
  constructor
  · intro r
    constructor
    · intro hr
      obtain ⟨a, b, rfl⟩ := dualNum_decomp r
      have hmul : dualX K * (algebraMap K (DualNum K) a + algebraMap K (DualNum K) b * dualX K) =
          algebraMap K (DualNum K) 0 + algebraMap K (DualNum K) a * dualX K := by
        calc dualX K * (algebraMap K (DualNum K) a + algebraMap K (DualNum K) b * dualX K)
            = algebraMap K (DualNum K) a * dualX K +
              algebraMap K (DualNum K) b * (dualX K * dualX K) := by ring
          _ = algebraMap K (DualNum K) 0 + algebraMap K (DualNum K) a * dualX K := by
              rw [dualX_sq, mul_zero, map_zero, zero_add, add_zero]
      change dualX K * (algebraMap K (DualNum K) a + algebraMap K (DualNum K) b * dualX K) = 0 at hr
      rw [hmul] at hr
      have ha : a = 0 := (dualNum_unique hr).2
      subst ha
      refine ⟨algebraMap K (DualNum K) b, ?_⟩
      change dualX K * algebraMap K (DualNum K) b = _
      simp [mul_comm]
    · rintro ⟨s, rfl⟩
      change dualX K * (dualX K * s) = 0
      rw [← mul_assoc, dualX_sq, zero_mul]
  · intro r
    constructor
    · intro hr
      change (Ideal.span ({dualX K} : Set (DualNum K))).mkQ r = 0 at hr
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at hr
      rcases hr with ⟨s, rfl⟩
      exact ⟨s, rfl⟩
    · rintro ⟨s, rfl⟩
      change (Ideal.span ({dualX K} : Set (DualNum K))).mkQ (dualX K * s) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
      exact ⟨s, rfl⟩

private noncomputable def dualEvAlg (K : Type v) [Field K] : DualNum K →ₐ[K] K :=
  Ideal.Quotient.liftₐ (Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial K)))
    (Polynomial.aeval (0 : K)) (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      simp)

private noncomputable def dualResModEquivK (K : Type v) [Field K] :
    DualResMod K ≃ₗ[K] K := by
  let ev := dualEvAlg K
  have hev_x : ev (dualX K) = 0 := by
    change Polynomial.aeval (0 : K) Polynomial.X = 0; simp
  have hker : ∀ r : DualNum K, ev r = 0 ↔ r ∈ Ideal.span ({dualX K} : Set (DualNum K)) := by
    intro r
    obtain ⟨a, b, rfl⟩ := dualNum_decomp r
    have hev : ev (algebraMap K (DualNum K) a + algebraMap K (DualNum K) b * dualX K) = a := by
      rw [map_add, AlgHom.commutes, map_mul, AlgHom.commutes, hev_x, mul_zero, add_zero]; rfl
    rw [hev, Ideal.mem_span_singleton]
    constructor
    · intro ha; subst ha
      exact ⟨algebraMap K (DualNum K) b, by rw [map_zero, zero_add, mul_comm]⟩
    · rintro ⟨s, hs⟩
      have h0 := congrArg ev hs
      rw [hev, map_mul, hev_x, zero_mul] at h0
      exact h0
  let evL : DualNum K →ₗ[K] K := ev.toLinearMap
  let fwd : DualResMod K →ₗ[K] K :=
    ((Ideal.span ({dualX K} : Set (DualNum K))).restrictScalars K).liftQ evL
      (fun r hr => (hker r).mpr hr)
  refine LinearEquiv.ofBijective fwd ⟨?_, ?_⟩
  · intro u v h
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    have hsub : evL (r - s) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr h
    exact (Submodule.Quotient.eq _).mpr ((hker (r - s)).mp hsub)
  · intro c
    refine ⟨Submodule.Quotient.mk (algebraMap K (DualNum K) c), ?_⟩
    change ev (algebraMap K (DualNum K) c) = c
    rw [AlgHom.commutes]; rfl

private lemma dualNum_proj_even {K : Type v} [Field K] (P : Type v) [AddCommGroup P]
    [Module (DualNum K) P] (hfin : Module.Finite (DualNum K) P)
    (hproj : Module.Projective (DualNum K) P) :
    let mK : Module K P := Module.compHom P (algebraMap K (DualNum K))
    @Module.Finite K P _ _ mK ∧ Even (@Module.finrank K P _ _ mK) := by
  let mK : Module K P := Module.compHom P (algebraMap K (DualNum K))
  haveI : Module.Finite K (DualNum K) := Module.Finite.equiv (dualNumEquivProd K).symm
  have htower : @IsScalarTower K (DualNum K) P _ _ mK.toSMul :=
    ⟨fun c r p => by
      have hcr : c • r = algebraMap K (DualNum K) c * r := by
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
        change Ideal.Quotient.mk _ (c • q) = Ideal.Quotient.mk _ (Polynomial.C c * q)
        rw [Polynomial.smul_eq_C_mul]
      rw [hcr]
      exact mul_smul (algebraMap K (DualNum K) c) r p⟩
  have hfinKP : @Module.Finite K P _ _ mK := by
    letI : Module K P := mK
    haveI : IsScalarTower K (DualNum K) P := htower
    haveI : Module.Finite (DualNum K) P := hfin
    exact Module.Finite.trans (DualNum K) P
  obtain ⟨r, i, s, hsplit⟩ : ∃ (r : ℕ) (i : P →ₗ[DualNum K] (Fin r → DualNum K))
      (s : (Fin r → DualNum K) →ₗ[DualNum K] P), s.comp i = LinearMap.id := by
    haveI := hfin
    haveI := hproj
    obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := DualNum K) (M := P)
    let f : (Fin t.card → DualNum K) →ₗ[DualNum K] P :=
      Fintype.linearCombination (DualNum K) (fun j : Fin t.card => (t.equivFin.symm j : P))
    have hsurj : Function.Surjective f := by
      intro x
      have hx : x ∈ Submodule.span (DualNum K) (t : Set P) := by rw [ht]; trivial
      have hrange : LinearMap.range f = Submodule.span (DualNum K) (t : Set P) := by
        rw [Fintype.range_linearCombination]
        congr 1; ext y
        constructor
        · rintro ⟨j, rfl⟩; exact (t.equivFin.symm j).2
        · intro hy; exact ⟨t.equivFin ⟨y, hy⟩, by simp⟩
      rwa [← hrange] at hx
    obtain ⟨i, hi⟩ := Module.projective_lifting_property f LinearMap.id hsurj
    exact ⟨t.card, i, f, hi⟩
  have hret : ∀ p : P, s (i p) = p := fun p => DFunLike.congr_fun hsplit p
  letI : Module K P := mK
  let mulX : P →ₗ[K] P :=
    { toFun := fun p => dualX K • p
      map_add' := fun p q => smul_add _ _ _
      map_smul' := fun c p => by
        change dualX K • (algebraMap K (DualNum K) c • p) =
          algebraMap K (DualNum K) c • (dualX K • p)
        rw [smul_smul, smul_smul, mul_comm] }
  have hker_eq_range : LinearMap.ker mulX = LinearMap.range mulX := by
    ext p
    constructor
    · intro hp
      change dualX K • p = 0 at hp
      have hcoord : ∀ j : Fin r, ∃ a : DualNum K, i p j = dualX K * a := by
        intro j
        have h0 : dualX K * (i p j) = 0 := by
          have := congrFun (congrArg i hp) j
          rwa [map_smul, Pi.smul_apply, smul_eq_mul, map_zero, Pi.zero_apply] at this
        obtain ⟨a, ha⟩ := ((dualResMod_exact K).1 (i p j)).mp h0
        exact ⟨a, ha.symm⟩
      let v : Fin r → DualNum K := fun j => (hcoord j).choose
      have hv : dualX K • v = i p := by
        ext j; exact ((hcoord j).choose_spec).symm
      refine ⟨s v, ?_⟩
      change dualX K • s v = p
      rw [← map_smul, hv, hret p]
    · rintro ⟨q, rfl⟩
      change dualX K • (dualX K • q) = 0
      rw [smul_smul, dualX_sq, zero_smul (DualNum K) q]
  haveI : Module.Finite K P := hfinKP
  have hrank := LinearMap.finrank_range_add_finrank_ker mulX
  rw [hker_eq_range] at hrank
  exact ⟨hfinKP, ⟨Module.finrank K ↥(LinearMap.range mulX), hrank.symm⟩⟩

private lemma dualNum_no_projRes {K : Type v} [Field K] :
    ∀ (n : ℕ) (M : Type v) [AddCommGroup M] [Module (DualNum K) M],
      HasFiniteProjRes (DualNum K) M n →
      let mK : Module K M := Module.compHom M (algebraMap K (DualNum K))
      @Module.Finite K M _ _ mK ∧ Even (@Module.finrank K M _ _ mK) := by
  intro n
  induction n with
  | zero =>
    intro M _ _ ⟨hfin, hproj⟩
    exact dualNum_proj_even M hfin hproj
  | succ m ih =>
    intro M _ _ ⟨P, _, _, hPfin, hPproj, f, hsurj, hkerRes⟩
    let mKP : Module K P := Module.compHom P (algebraMap K (DualNum K))
    let mKM : Module K M := Module.compHom M (algebraMap K (DualNum K))
    let mKK : Module K ↥(LinearMap.ker f) := Module.compHom _ (algebraMap K (DualNum K))
    obtain ⟨hPKfin, hPKeven⟩ := dualNum_proj_even P hPfin hPproj
    obtain ⟨hKKfin, hKKeven⟩ := ih ↥(LinearMap.ker f) hkerRes
    letI : Module K P := mKP
    letI : Module K M := mKM
    letI : Module K ↥(LinearMap.ker f) := mKK
    let fK : P →ₗ[K] M :=
      { toFun := f
        map_add' := f.map_add
        map_smul' := fun c p => f.map_smul (algebraMap K (DualNum K) c) p }
    haveI : Module.Finite K P := hPKfin
    have hfinM : Module.Finite K M := Module.Finite.of_surjective fK hsurj
    have hrank := LinearMap.finrank_range_add_finrank_ker fK
    rw [show LinearMap.range fK = ⊤ from LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrank
    have hkereq : Module.finrank K ↥(LinearMap.ker fK) = Module.finrank K ↥(LinearMap.ker f) := rfl
    rw [hkereq] at hrank
    obtain ⟨a, ha⟩ := hPKeven
    obtain ⟨b, hb⟩ := hKKeven
    exact ⟨hfinM, ⟨a - b, by omega⟩⟩

private lemma freeRes_imp_projRes {R : Type v} [CommRing R] :
    ∀ (n : ℕ) (M : Type v) [AddCommGroup M] [Module R M],
      HasFiniteFreeRes R M n → HasFiniteProjRes R M n := by
  intro n
  induction n with
  | zero =>
    intro M _ _ ⟨r, ⟨e⟩⟩
    exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩
  | succ m ih =>
    intro M _ _ ⟨r, f, hsurj, hk⟩
    exact ⟨Fin r → R, inferInstance, inferInstance, inferInstance, inferInstance,
      f, hsurj, ih _ hk⟩

-- Nodal curve K[x, y] / (xy)

private lemma nodeX_mul_nodeY {K : Type v} [Field K] : nodeX K * nodeY K = 0 := by
  change Ideal.Quotient.mk _ (MvPolynomial.X 0 * MvPolynomial.X 1) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

private noncomputable def nodeEvX (K : Type v) [Field K] : NodeRing K →ₐ[K] Polynomial K :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![Polynomial.X, 0]) (by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    simp)

private noncomputable def nodeEvY (K : Type v) [Field K] : NodeRing K →ₐ[K] Polynomial K :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![0, Polynomial.X]) (by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    simp)

private lemma node_evX_x {K : Type v} [Field K] : nodeEvX K (nodeX K) = Polynomial.X := by
  change MvPolynomial.aeval ![Polynomial.X, 0] (MvPolynomial.X 0) = _; simp
private lemma node_evX_y {K : Type v} [Field K] : nodeEvX K (nodeY K) = 0 := by
  change MvPolynomial.aeval ![Polynomial.X, 0] (MvPolynomial.X 1) = _; simp
private lemma node_evY_x {K : Type v} [Field K] : nodeEvY K (nodeX K) = 0 := by
  change MvPolynomial.aeval ![0, Polynomial.X] (MvPolynomial.X 0) = _; simp
private lemma node_evY_y {K : Type v} [Field K] : nodeEvY K (nodeY K) = Polynomial.X := by
  change MvPolynomial.aeval ![0, Polynomial.X] (MvPolynomial.X 1) = _; simp

private lemma algHom_aeval {K A B : Type v} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] (f : A →ₐ[K] B) (x : A) (p : Polynomial K) :
    f (Polynomial.aeval x p) = Polynomial.aeval (f x) p := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a _ => simp [map_mul, map_pow]

private lemma poly_aeval_zero {K : Type v} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (p : Polynomial K) :
    Polynomial.aeval (0 : A) p = algebraMap K A (p.coeff 0) := by
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a _ => simp [map_mul, map_pow, pow_succ]

private lemma nodeEvX_aevalX {K : Type v} [Field K] (p : Polynomial K) :
    nodeEvX K (Polynomial.aeval (nodeX K) p) = p := by
  rw [algHom_aeval, node_evX_x]
  exact Polynomial.aeval_X_left_apply p

private lemma nodeEvX_aevalY {K : Type v} [Field K] (q : Polynomial K) :
    nodeEvX K (Polynomial.aeval (nodeY K) q) = Polynomial.C (q.coeff 0) := by
  rw [algHom_aeval, node_evX_y, poly_aeval_zero]; rfl

private lemma nodeEvY_aevalX {K : Type v} [Field K] (p : Polynomial K) :
    nodeEvY K (Polynomial.aeval (nodeX K) p) = Polynomial.C (p.coeff 0) := by
  rw [algHom_aeval, node_evY_x, poly_aeval_zero]; rfl

private lemma nodeEvY_aevalY {K : Type v} [Field K] (q : Polynomial K) :
    nodeEvY K (Polynomial.aeval (nodeY K) q) = q := by
  rw [algHom_aeval, node_evY_y]
  exact Polynomial.aeval_X_left_apply q

private lemma eval_nodeEvX_monomial {K : Type v} [Field K] (e : Fin 2 →₀ ℕ) (c : K) (k : ℕ) :
    (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial K)] (MvPolynomial.monomial e c)).coeff k =
      if e 1 = 0 ∧ e 0 = k then c else 0 := by
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  by_cases h1 : e 1 = 0
  · rw [h1, pow_zero, mul_one, show algebraMap K (Polynomial K) c = Polynomial.C c from rfl,
        Polynomial.coeff_C_mul_X_pow]
    by_cases h0 : e 0 = k
    · rw [if_pos h0.symm, if_pos ⟨rfl, h0⟩]
    · rw [if_neg (fun h => h0 h.symm), if_neg (fun h => h0 h.2)]
  · rw [zero_pow h1, mul_zero, mul_zero, Polynomial.coeff_zero, if_neg (fun h => h1 h.1)]

private lemma eval_nodeEvY_monomial {K : Type v} [Field K] (e : Fin 2 →₀ ℕ) (c : K) (k : ℕ) :
    (MvPolynomial.aeval ![(0 : Polynomial K), Polynomial.X] (MvPolynomial.monomial e c)).coeff k =
      if e 0 = 0 ∧ e 1 = k then c else 0 := by
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  by_cases h0 : e 0 = 0
  · rw [h0, pow_zero, one_mul, show algebraMap K (Polynomial K) c = Polynomial.C c from rfl,
        Polynomial.coeff_C_mul_X_pow]
    by_cases h1 : e 1 = k
    · rw [if_pos h1.symm, if_pos ⟨rfl, h1⟩]
    · rw [if_neg (fun h => h1 h.symm), if_neg (fun h => h1 h.2)]
  · rw [zero_pow h0, zero_mul, mul_zero, Polynomial.coeff_zero, if_neg (fun h => h0 h.1)]

private lemma node_eq_zero_of_ev {K : Type v} [Field K] {r : NodeRing K}
    (hx : nodeEvX K r = 0) (hy : nodeEvY K r = 0) : r = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hsum : p = ∑ d ∈ p.support, MvPolynomial.monomial d (MvPolynomial.coeff d p) := p.as_sum
  conv_rhs => rw [hsum]
  refine Finset.dvd_sum (fun d hd => ?_)
  by_cases h1 : d 1 = 0
  · exfalso
    have hcoeff : (nodeEvX K (Ideal.Quotient.mk _ p)).coeff (d 0) = MvPolynomial.coeff d p := by
      change (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial K)] p).coeff (d 0) = _
      conv_lhs => rw [hsum]
      rw [map_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single d]
      · rw [eval_nodeEvX_monomial, if_pos ⟨h1, rfl⟩]
      · intro e _ hed
        rw [eval_nodeEvX_monomial, if_neg]
        rintro ⟨he1, he0⟩
        exact hed (by ext i; fin_cases i <;> simp [he0, he1, h1])
      · intro h; exact absurd hd h
    rw [hx, Polynomial.coeff_zero] at hcoeff
    exact MvPolynomial.mem_support_iff.mp hd hcoeff.symm
  · by_cases h0 : d 0 = 0
    · exfalso
      have hcoeff : (nodeEvY K (Ideal.Quotient.mk _ p)).coeff (d 1) = MvPolynomial.coeff d p := by
        change (MvPolynomial.aeval ![(0 : Polynomial K), Polynomial.X] p).coeff (d 1) = _
        conv_lhs => rw [hsum]
        rw [map_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single d]
        · rw [eval_nodeEvY_monomial, if_pos ⟨h0, rfl⟩]
        · intro e _ hed
          rw [eval_nodeEvY_monomial, if_neg]
          rintro ⟨he0, he1⟩
          exact hed (by ext i; fin_cases i <;> simp [he0, he1, h0])
        · intro h; exact absurd hd h
      rw [hy, Polynomial.coeff_zero] at hcoeff
      exact MvPolynomial.mem_support_iff.mp hd hcoeff.symm
    · have h0pos : 1 ≤ d 0 := Nat.pos_of_ne_zero h0
      have h1pos : 1 ≤ d 1 := Nat.pos_of_ne_zero h1
      let e : Fin 2 →₀ ℕ := d - (Finsupp.single 0 1 + Finsupp.single 1 1)
      have hd_eq : Finsupp.single 0 1 + Finsupp.single 1 1 + e = d := by
        ext i; fin_cases i
        · simp [e, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]; omega
        · simp [e, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]; omega
      have hmono : MvPolynomial.monomial d (MvPolynomial.coeff d p) =
          MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.monomial e (MvPolynomial.coeff d p) := by
        rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) = MvPolynomial.monomial (Finsupp.single 0 1) 1 from rfl,
            show (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) = MvPolynomial.monomial (Finsupp.single 1 1) 1 from rfl,
            MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, one_mul, one_mul, hd_eq]
      rw [hmono]
      exact dvd_mul_right _ _

private lemma node_ev_coeff0_eq {K : Type v} [Field K] (r : NodeRing K) :
    (nodeEvX K r).coeff 0 = (nodeEvY K r).coeff 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
  change (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial K)] f).coeff 0 =
    (MvPolynomial.aeval ![(0 : Polynomial K), Polynomial.X] f).coeff 0
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero]
  have e1 : Polynomial.aeval (0 : K) (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial K)] f) =
      MvPolynomial.aeval ![(0 : K), 0] f := by
    change (Polynomial.aeval (0 : K)).comp (MvPolynomial.aeval ![Polynomial.X, 0]) f = _
    rw [MvPolynomial.comp_aeval]
    congr 1; ext i; fin_cases i <;> simp
  have e2 : Polynomial.aeval (0 : K) (MvPolynomial.aeval ![(0 : Polynomial K), Polynomial.X] f) =
      MvPolynomial.aeval ![(0 : K), 0] f := by
    change (Polynomial.aeval (0 : K)).comp (MvPolynomial.aeval ![0, Polynomial.X]) f = _
    rw [MvPolynomial.comp_aeval]
    congr 1; ext i; fin_cases i <;> simp
  exact e1.trans e2.symm

private lemma node_decomp {K : Type v} [Field K] (r : NodeRing K) :
    ∃ (p q : Polynomial K),
      r = Polynomial.aeval (nodeX K) p + Polynomial.aeval (nodeY K) q ∧ q.coeff 0 = 0 := by
  let p := nodeEvX K r
  let q := nodeEvY K r - Polynomial.C ((nodeEvY K r).coeff 0)
  have hq0 : q.coeff 0 = 0 := by simp [q]
  refine ⟨p, q, ?_, hq0⟩
  apply sub_eq_zero.mp
  apply node_eq_zero_of_ev
  · rw [map_sub, map_add, nodeEvX_aevalX, nodeEvX_aevalY, hq0, map_zero, add_zero, sub_self]
  · rw [map_sub, map_add, nodeEvY_aevalX, nodeEvY_aevalY, node_ev_coeff0_eq r]
    simp [q]

private lemma node_exact {K : Type v} [Field K] :
    Function.Exact (LinearMap.mulLeft (NodeRing K) (nodeY K))
      (LinearMap.mulLeft (NodeRing K) (nodeX K)) ∧
    Function.Exact (LinearMap.mulLeft (NodeRing K) (nodeX K))
      (LinearMap.mulLeft (NodeRing K) (nodeY K)) ∧
    Function.Exact (LinearMap.mulLeft (NodeRing K) (nodeX K))
      (Ideal.span ({nodeX K} : Set (NodeRing K))).mkQ := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    constructor
    · intro hr
      change nodeX K * r = 0 at hr
      have hx0 : nodeEvX K r = 0 := by
        have := congrArg (nodeEvX K) hr
        rw [map_mul, node_evX_x, map_zero] at this
        exact (mul_eq_zero.mp this).resolve_left Polynomial.X_ne_zero
      have hy0 : (nodeEvY K r).coeff 0 = 0 := by
        rw [← node_ev_coeff0_eq r, hx0, Polynomial.coeff_zero]
      obtain ⟨s, hs⟩ : Polynomial.X ∣ nodeEvY K r := Polynomial.X_dvd_iff.mpr hy0
      refine ⟨Polynomial.aeval (nodeY K) s, ?_⟩
      change nodeY K * Polynomial.aeval (nodeY K) s = r
      apply sub_eq_zero.mp
      apply node_eq_zero_of_ev
      · rw [map_sub, map_mul, node_evX_y, zero_mul, hx0, sub_self]
      · rw [map_sub, map_mul, node_evY_y, nodeEvY_aevalY, ← hs, sub_self]
    · rintro ⟨s, rfl⟩
      change nodeX K * (nodeY K * s) = 0
      rw [← mul_assoc, nodeX_mul_nodeY, zero_mul]
  · intro r
    constructor
    · intro hr
      change nodeY K * r = 0 at hr
      have hy0 : nodeEvY K r = 0 := by
        have := congrArg (nodeEvY K) hr
        rw [map_mul, node_evY_y, map_zero] at this
        exact (mul_eq_zero.mp this).resolve_left Polynomial.X_ne_zero
      have hx0 : (nodeEvX K r).coeff 0 = 0 := by
        rw [node_ev_coeff0_eq r, hy0, Polynomial.coeff_zero]
      obtain ⟨s, hs⟩ : Polynomial.X ∣ nodeEvX K r := Polynomial.X_dvd_iff.mpr hx0
      refine ⟨Polynomial.aeval (nodeX K) s, ?_⟩
      change nodeX K * Polynomial.aeval (nodeX K) s = r
      apply sub_eq_zero.mp
      apply node_eq_zero_of_ev
      · rw [map_sub, map_mul, node_evX_x, nodeEvX_aevalX, ← hs, sub_self]
      · rw [map_sub, map_mul, node_evY_x, zero_mul, hy0, sub_self]
    · rintro ⟨s, rfl⟩
      change nodeY K * (nodeX K * s) = 0
      rw [← mul_assoc, mul_comm (nodeY K) (nodeX K), nodeX_mul_nodeY, zero_mul]
  · intro r
    constructor
    · intro hr
      change (Ideal.span ({nodeX K} : Set (NodeRing K))).mkQ r = 0 at hr
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at hr
      rcases hr with ⟨s, rfl⟩; exact ⟨s, rfl⟩
    · rintro ⟨s, rfl⟩
      change (Ideal.span ({nodeX K} : Set (NodeRing K))).mkQ (nodeX K * s) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
      exact ⟨s, rfl⟩

private lemma nodeT_nzd_ring {K : Type v} [Field K] {r : NodeRing K}
    (h : (nodeX K - nodeY K) * r = 0) : r = 0 := by
  apply node_eq_zero_of_ev
  · have := congrArg (nodeEvX K) h
    rw [map_mul, map_sub, node_evX_x, node_evX_y, sub_zero, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left Polynomial.X_ne_zero
  · have := congrArg (nodeEvY K) h
    rw [map_mul, map_sub, node_evY_x, node_evY_y, zero_sub, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr Polynomial.X_ne_zero)

private lemma nodeT_nzd_branch {K : Type v} [Field K] {m : NodeBranch K}
    (h : (nodeX K - nodeY K) • m = 0) : m = 0 := by
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  change (Submodule.Quotient.mk ((nodeX K - nodeY K) * r) : NodeBranch K) = 0 at h
  rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at h
  rcases h with ⟨s, hs⟩
  have hy := congrArg (nodeEvY K) hs
  rw [map_mul, map_sub, node_evY_x, node_evY_y, zero_sub, map_mul, node_evY_x, zero_mul] at hy
  have hy0 : nodeEvY K r = 0 :=
    (mul_eq_zero.mp hy).resolve_left (neg_ne_zero.mpr Polynomial.X_ne_zero)
  have hmem : nodeY K * r = 0 := node_eq_zero_of_ev
    (by rw [map_mul, node_evX_y, zero_mul]) (by rw [map_mul, hy0, mul_zero])
  obtain ⟨t, ht⟩ := ((node_exact (K := K)).2.1 r).mp hmem
  rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
  exact ⟨t, ht.symm⟩

private lemma poly_aeval_dualX {K : Type v} [Field K] (p : Polynomial K) :
    Polynomial.aeval (dualX K) p = Ideal.Quotient.mk _ p := by
  induction p using Polynomial.induction_on with
  | C a => simp [Polynomial.aeval_C]; rfl
  | add p q hp hq =>
    change Polynomial.aeval (dualX K) (p + q) = Ideal.Quotient.mk _ p + Ideal.Quotient.mk _ q
    rw [map_add, hp, hq]
  | monomial n a ih =>
    change Polynomial.aeval (dualX K) (Polynomial.C a * Polynomial.X ^ (n + 1)) =
      Ideal.Quotient.mk _ (Polynomial.C a * Polynomial.X ^ (n + 1))
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    rfl

private lemma nodeModT_finrank (K : Type v) [Field K] :
    letI : Module K (NodeRing K ⧸ Submodule.span (NodeRing K) {nodeX K - nodeY K}) :=
      Submodule.Quotient.module' _
    Module.finrank K (NodeRing K ⧸ Submodule.span (NodeRing K) {nodeX K - nodeY K}) = 2 := by
  let I : Ideal (NodeRing K) := Ideal.span {nodeX K - nodeY K}
  let φ : NodeRing K →ₐ[K] DualNum K :=
    Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![dualX K, dualX K]) (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      simp [dualX_sq])
  have hφ_x : φ (nodeX K) = dualX K := by
    change MvPolynomial.aeval ![dualX K, dualX K] (MvPolynomial.X 0) = _; simp
  have hφ_y : φ (nodeY K) = dualX K := by
    change MvPolynomial.aeval ![dualX K, dualX K] (MvPolynomial.X 1) = _; simp
  have hker : ∀ r : NodeRing K, φ r = 0 ↔ r ∈ I := by
    intro r
    constructor
    · intro h0
      obtain ⟨p, q, hr_eq, _⟩ := node_decomp r
      rw [hr_eq] at h0 ⊢
      have hφ_pq : φ (Polynomial.aeval (nodeX K) p + Polynomial.aeval (nodeY K) q) =
          Polynomial.aeval (dualX K) (p + q) := by
        rw [map_add, algHom_aeval, algHom_aeval, hφ_x, hφ_y, map_add]
      rw [hφ_pq, poly_aeval_dualX, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
      have hmem_x2 : nodeX K ^ 2 ∈ I := by
        have : nodeX K ^ 2 = nodeX K * (nodeX K - nodeY K) + nodeX K * nodeY K := by ring
        rw [this, nodeX_mul_nodeY, add_zero]
        exact Ideal.mul_mem_left I _ (Ideal.subset_span rfl)
      have hmk_y : Ideal.Quotient.mk I (nodeY K) = Ideal.Quotient.mk I (nodeX K) :=
        Ideal.Quotient.eq.mpr (by
          rw [show nodeY K - nodeX K = -(nodeX K - nodeY K) by ring]
          exact I.neg_mem (Ideal.subset_span rfl))
      have hmk_x2 : Ideal.Quotient.mk I (nodeX K) ^ 2 = 0 := by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hmem_x2
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      rcases h0 with ⟨s, hs⟩
      let ψ : NodeRing K →ₐ[K] NodeRing K ⧸ I := Ideal.Quotient.mkₐ K I
      have hψ_aeval : ∀ (a : NodeRing K) (f : Polynomial K),
          ψ (Polynomial.aeval a f) = Polynomial.aeval (ψ a) f := by
        intro a f
        induction f using Polynomial.induction_on with
        | C c => simp [Polynomial.aeval_C, ψ.commutes]
        | add f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        | monomial n c _ => simp [pow_succ, map_mul]
      change ψ (Polynomial.aeval (nodeX K) p + Polynomial.aeval (nodeY K) q) = 0
      rw [map_add, hψ_aeval (nodeX K) p, hψ_aeval (nodeY K) q,
          show ψ (nodeY K) = ψ (nodeX K) from hmk_y, ← map_add, hs, map_mul, map_pow,
          Polynomial.aeval_X, show ψ (nodeX K) ^ 2 = 0 from hmk_x2]
      exact (MulZeroClass.zero_mul ((Polynomial.aeval (ψ (nodeX K))) s) :
        (0 : NodeRing K ⧸ I) * (Polynomial.aeval (ψ (nodeX K))) s = 0)
    · intro hr
      have hmem : r ∈ RingHom.ker φ.toRingHom :=
        Ideal.span_le.mpr (by
          rintro _ rfl
          change φ (nodeX K - nodeY K) = 0
          rw [map_sub, hφ_x, hφ_y, sub_self]) hr
      exact hmem
  let e : (NodeRing K ⧸ I) ≃ₗ[K] DualNum K := by
    let f : (NodeRing K ⧸ I) →ₗ[K] DualNum K :=
      (I.restrictScalars K).liftQ φ.toLinearMap (fun r hr => (hker r).mpr hr)
    refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
    · intro u v h
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ u
      obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      have hsub : φ (r - s) = 0 := by
        rw [map_sub]
        have h' : φ r = φ s := h
        exact sub_eq_zero.mpr h'
      exact (Submodule.Quotient.eq _).mpr ((hker (r - s)).mp hsub)
    · intro d
      obtain ⟨a, b, rfl⟩ := dualNum_decomp d
      refine ⟨Submodule.Quotient.mk (algebraMap K (NodeRing K) a +
        algebraMap K (NodeRing K) b * nodeX K), ?_⟩
      change φ (algebraMap K (NodeRing K) a + algebraMap K (NodeRing K) b * nodeX K) = _
      rw [map_add, AlgHom.commutes, map_mul, AlgHom.commutes, hφ_x]
  rw [show Module.finrank K (NodeRing K ⧸ Submodule.span (NodeRing K) {nodeX K - nodeY K}) =
      Module.finrank K (NodeRing K ⧸ I) from rfl, e.finrank_eq, finrank_dualNum]

private noncomputable def mulTLin {K : Type v} [Field K] (M : Type v) [AddCommGroup M]
    [Module (NodeRing K) M] :
    letI : Module K M := Module.compHom M (algebraMap K (NodeRing K))
    M →ₗ[K] M :=
  letI : Module K M := Module.compHom M (algebraMap K (NodeRing K))
  { toFun := fun m => (nodeX K - nodeY K) • m
    map_add' := fun _ _ => smul_add _ _ _
    map_smul' := fun c m => by
      change (nodeX K - nodeY K) • (algebraMap K (NodeRing K) c • m) =
        algebraMap K (NodeRing K) c • ((nodeX K - nodeY K) • m)
      rw [smul_smul, smul_smul, mul_comm (nodeX K - nodeY K)] }

private lemma node_modT_even {K : Type v} [Field K] :
    ∀ (n : ℕ) (M : Type v) [AddCommGroup M] [Module (NodeRing K) M],
      (∀ m : M, (nodeX K - nodeY K) • m = 0 → m = 0) →
      HasFiniteFreeRes (NodeRing K) M n →
      letI : Module K M := Module.compHom M (algebraMap K (NodeRing K))
      Module.Finite K (M ⧸ LinearMap.range (mulTLin (K := K) M)) ∧
      Even (Module.finrank K (M ⧸ LinearMap.range (mulTLin (K := K) M))) := by
  intro n
  induction n with
  | zero =>
    intro M _ _ _ ⟨r, ⟨e⟩⟩
    letI : Module K M := Module.compHom M (algebraMap K (NodeRing K))
    letI : Module K (NodeRing K ⧸ Submodule.span (NodeRing K) {nodeX K - nodeY K}) :=
      Submodule.Quotient.module' _
    let eQ : (M ⧸ LinearMap.range (mulTLin (K := K) M)) ≃ₗ[K]
        (Fin r → (NodeRing K ⧸ Submodule.span (NodeRing K) {nodeX K - nodeY K})) := by
      let fwdPre : M →ₗ[K]
          (Fin r → (NodeRing K ⧸ Submodule.span (NodeRing K) {nodeX K - nodeY K})) :=
        { toFun := fun m j => Submodule.Quotient.mk (e.symm m j)
          map_add' := fun m₁ m₂ => by ext j; simp [map_add]
          map_smul' := fun c m => by
            ext j
            have : e.symm (algebraMap K (NodeRing K) c • m) =
                algebraMap K (NodeRing K) c • e.symm m := e.symm.map_smul _ _
            change Submodule.Quotient.mk (e.symm (algebraMap K (NodeRing K) c • m) j) = _
            rw [this, Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def]
            rfl }
      let fwd : (M ⧸ LinearMap.range (mulTLin (K := K) M)) →ₗ[K] _ :=
        (LinearMap.range (mulTLin (K := K) M)).liftQ fwdPre (by
          rintro _ ⟨m, rfl⟩
          ext j
          change Submodule.Quotient.mk (e.symm ((nodeX K - nodeY K) • m) j) = 0
          rw [e.symm.map_smul, Pi.smul_apply, smul_eq_mul, Submodule.Quotient.mk_eq_zero,
              Ideal.mem_span_singleton]
          exact ⟨e.symm m j, rfl⟩)
      refine LinearEquiv.ofBijective fwd ⟨?_, ?_⟩
      · intro u v h
        obtain ⟨m₁, rfl⟩ := Submodule.Quotient.mk_surjective _ u
        obtain ⟨m₂, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        rw [Submodule.Quotient.eq]
        have hcoord : ∀ j : Fin r, ∃ a : NodeRing K,
            e.symm (m₁ - m₂) j = (nodeX K - nodeY K) * a := by
          intro j
          have h0 : Submodule.Quotient.mk (p := Submodule.span (NodeRing K) {nodeX K - nodeY K})
              (e.symm (m₁ - m₂) j) = 0 := by
            change fwdPre (m₁ - m₂) j = 0
            rw [map_sub, Pi.sub_apply]
            exact sub_eq_zero.mpr (congrFun h j)
          rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at h0
          exact h0
        refine ⟨e (fun j => (hcoord j).choose), ?_⟩
        change (nodeX K - nodeY K) • e (fun j => (hcoord j).choose) = m₁ - m₂
        rw [← e.map_smul]
        have : (nodeX K - nodeY K) • (fun j => (hcoord j).choose) = e.symm (m₁ - m₂) := by
          ext j; exact ((hcoord j).choose_spec).symm
        rw [this, e.apply_symm_apply]
      · intro v
        let w : Fin r → NodeRing K := fun j => (Submodule.Quotient.mk_surjective _ (v j)).choose
        refine ⟨Submodule.Quotient.mk (e w), ?_⟩
        ext j
        change Submodule.Quotient.mk (e.symm (e w) j) = v j
        rw [e.symm_apply_apply]
        exact (Submodule.Quotient.mk_surjective _ (v j)).choose_spec
    haveI : Module.Finite K (NodeRing K ⧸ Submodule.span (NodeRing K) {nodeX K - nodeY K}) :=
      Module.finite_of_finrank_pos (by rw [nodeModT_finrank K]; norm_num)
    haveI : Module.Free K (NodeRing K ⧸ Submodule.span (NodeRing K) {nodeX K - nodeY K}) :=
      Module.Free.of_divisionRing K _
    refine ⟨Module.Finite.equiv eQ.symm, ⟨r, ?_⟩⟩
    rw [eQ.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, nodeModT_finrank K]
    omega
  | succ m ih =>
    intro M _ _ hM_nzd ⟨r, f, hsurj, hkerRes⟩
    let t := nodeX K - nodeY K
    have hK_nzd : ∀ k : ↥(LinearMap.ker f), t • k = 0 → k = 0 := by
      intro k hk
      apply Subtype.ext; ext j
      exact nodeT_nzd_ring (congrFun (congrArg Subtype.val hk) j)
    letI : Module K M := Module.compHom M (algebraMap K (NodeRing K))
    letI : Module K (Fin r → NodeRing K) := Module.compHom _ (algebraMap K (NodeRing K))
    letI : Module K ↥(LinearMap.ker f) := Module.compHom _ (algebraMap K (NodeRing K))
    obtain ⟨hKKfin, hKKeven⟩ := ih ↥(LinearMap.ker f) hK_nzd hkerRes
    have ⟨hFFfin, hFFeven⟩ :
        Module.Finite K ((Fin r → NodeRing K) ⧸ LinearMap.range (mulTLin (K := K) (Fin r → NodeRing K))) ∧
        Even (Module.finrank K ((Fin r → NodeRing K) ⧸ LinearMap.range (mulTLin (K := K) (Fin r → NodeRing K)))) := by
      letI : Module K (NodeRing K ⧸ Submodule.span (NodeRing K) {t}) := Submodule.Quotient.module' _
      let eF : ((Fin r → NodeRing K) ⧸ LinearMap.range (mulTLin (K := K) (Fin r → NodeRing K))) ≃ₗ[K]
          (Fin r → (NodeRing K ⧸ Submodule.span (NodeRing K) {t})) := by
        let fp : (Fin r → NodeRing K) →ₗ[K]
            (Fin r → (NodeRing K ⧸ Submodule.span (NodeRing K) {t})) :=
          { toFun := fun v j => Submodule.Quotient.mk (v j)
            map_add' := fun _ _ => rfl
            map_smul' := fun c v => by
              ext j
              change Submodule.Quotient.mk (p := Submodule.span (NodeRing K) {t})
                (algebraMap K (NodeRing K) c * v j) =
                c • Submodule.Quotient.mk (p := Submodule.span (NodeRing K) {t}) (v j)
              have hc : algebraMap K (NodeRing K) c * v j = c • v j := by
                obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (v j)
                rw [← hq]
                change Ideal.Quotient.mk _ (MvPolynomial.C c * q) = Ideal.Quotient.mk _ (c • q)
                rw [MvPolynomial.smul_eq_C_mul]
              rw [hc]
              exact (Submodule.Quotient.mk_smul (Submodule.span (NodeRing K) {t}) c (v j)).symm }
        let fQ := (LinearMap.range (mulTLin (K := K) (Fin r → NodeRing K))).liftQ fp (by
          rintro _ ⟨v, rfl⟩; ext j
          change Submodule.Quotient.mk (t * v j) = 0
          rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]; exact ⟨v j, rfl⟩)
        refine LinearEquiv.ofBijective fQ ⟨?_, ?_⟩
        · intro u v h
          obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ u
          obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ v
          rw [Submodule.Quotient.eq]
          have hc : ∀ j : Fin r, ∃ w : NodeRing K, a j - b j = t * w := fun j => by
            have h0 : Submodule.Quotient.mk (p := Submodule.span (NodeRing K) {t}) (a j - b j) = 0 := by
              change fp (a - b) j = 0
              rw [map_sub, Pi.sub_apply]
              exact sub_eq_zero.mpr (congrFun h j)
            rwa [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at h0
          refine ⟨fun j => (hc j).choose, ?_⟩
          ext j; exact ((hc j).choose_spec).symm
        · intro v
          refine ⟨Submodule.Quotient.mk (fun j => (Submodule.Quotient.mk_surjective _ (v j)).choose), ?_⟩
          ext j; exact (Submodule.Quotient.mk_surjective _ (v j)).choose_spec
      haveI : Module.Finite K (NodeRing K ⧸ Submodule.span (NodeRing K) {t}) :=
        Module.finite_of_finrank_pos (by rw [nodeModT_finrank K]; norm_num)
      haveI : Module.Free K (NodeRing K ⧸ Submodule.span (NodeRing K) {t}) :=
        Module.Free.of_divisionRing K _
      refine ⟨Module.Finite.equiv eF.symm, ⟨r, ?_⟩⟩
      rw [eF.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, nodeModT_finrank K]
      omega
    let fK : (Fin r → NodeRing K) →ₗ[K] M :=
      { toFun := f
        map_add' := f.map_add
        map_smul' := fun c v => f.map_smul (algebraMap K (NodeRing K) c) v }
    let subK : ↥(LinearMap.ker f) →ₗ[K] (Fin r → NodeRing K) :=
      { toFun := Subtype.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let pQ : ((Fin r → NodeRing K) ⧸ LinearMap.range (mulTLin (K := K) (Fin r → NodeRing K))) →ₗ[K]
        (M ⧸ LinearMap.range (mulTLin (K := K) M)) :=
      (LinearMap.range (mulTLin (K := K) (Fin r → NodeRing K))).liftQ
        ((LinearMap.range (mulTLin (K := K) M)).mkQ.comp fK) (by
          rintro _ ⟨v, rfl⟩
          change Submodule.Quotient.mk (f (t • v)) = 0
          rw [Submodule.Quotient.mk_eq_zero, map_smul]
          exact ⟨f v, rfl⟩)
    let iQ : (↥(LinearMap.ker f) ⧸ LinearMap.range (mulTLin (K := K) ↥(LinearMap.ker f))) →ₗ[K]
        ((Fin r → NodeRing K) ⧸ LinearMap.range (mulTLin (K := K) (Fin r → NodeRing K))) :=
      (LinearMap.range (mulTLin (K := K) ↥(LinearMap.ker f))).liftQ
        ((LinearMap.range (mulTLin (K := K) (Fin r → NodeRing K))).mkQ.comp subK) (by
          rintro _ ⟨k, rfl⟩
          change Submodule.Quotient.mk (t • k.1) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact ⟨k.1, rfl⟩)
    have hpQ_surj : Function.Surjective pQ := by
      intro q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨v, rfl⟩ := hsurj x
      exact ⟨Submodule.Quotient.mk v, rfl⟩
    have hiQ_inj : Function.Injective iQ := by
      intro u v h
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ u
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      rw [Submodule.Quotient.eq]
      have hsub : Submodule.Quotient.mk
          (p := LinearMap.range (mulTLin (K := K) (Fin r → NodeRing K))) (a.1 - b.1) = 0 := by
        have h' : iQ (Submodule.Quotient.mk a) - iQ (Submodule.Quotient.mk b) = 0 := sub_eq_zero.mpr h
        rwa [← map_sub] at h'
      rw [Submodule.Quotient.mk_eq_zero] at hsub
      rcases hsub with ⟨w, hw⟩
      have hfw : f w = 0 := by
        apply hM_nzd
        change t • f w = 0
        rw [← map_smul, show t • w = a.1 - b.1 from hw, map_sub, a.2, b.2, sub_self]
      exact ⟨⟨w, hfw⟩, Subtype.ext hw⟩
    have hexQ : LinearMap.range iQ = LinearMap.ker pQ := by
      ext q
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      constructor
      · rintro ⟨u, hu⟩
        obtain ⟨k, rfl⟩ := Submodule.Quotient.mk_surjective _ u
        rw [← hu]
        change Submodule.Quotient.mk (f k.1) = 0
        rw [k.2]; rfl
      · intro h0
        change Submodule.Quotient.mk (p := LinearMap.range (mulTLin (K := K) M)) (f v) = 0 at h0
        rw [Submodule.Quotient.mk_eq_zero] at h0
        rcases h0 with ⟨x, hx⟩
        obtain ⟨w, rfl⟩ := hsurj x
        have hker_vw : v - t • w ∈ LinearMap.ker f := by
          change f (v - t • w) = 0
          rw [map_sub, map_smul, show t • f w = f v from hx, sub_self]
        refine ⟨Submodule.Quotient.mk ⟨v - t • w, hker_vw⟩, ?_⟩
        change Submodule.Quotient.mk (v - t • w) = Submodule.Quotient.mk v
        rw [Submodule.Quotient.eq]
        exact ⟨-w, by change t • (-w) = v - t • w - v; module⟩
    haveI := hFFfin
    haveI := hKKfin
    have hMMfin : Module.Finite K (M ⧸ LinearMap.range (mulTLin (K := K) M)) :=
      Module.Finite.of_surjective pQ hpQ_surj
    have hrank := LinearMap.finrank_range_add_finrank_ker pQ
    rw [show LinearMap.range pQ = ⊤ from LinearMap.range_eq_top.mpr hpQ_surj, finrank_top, ← hexQ,
        LinearMap.finrank_range_of_inj hiQ_inj] at hrank
    obtain ⟨a, ha⟩ := hFFeven
    obtain ⟨b, hb⟩ := hKKeven
    exact ⟨hMMfin, ⟨a - b, by omega⟩⟩

end OMA.P_mo_425909

open OMA.P_mo_425909

theorem OMA.solution : type_of% @OMA.S_mo_425909.main := by
  intro K _
  refine ⟨⟨?_, (dualResMod_exact K).1, (dualResMod_exact K).2, ?_, ?_, ?_⟩,
          ⟨?_, (node_exact (K := K)).1, (node_exact (K := K)).2.1, (node_exact (K := K)).2.2, ?_⟩, ?_⟩
  · infer_instance
  · intro n hres
    have hev := (dualNum_no_projRes n (DualResMod K) (freeRes_imp_projRes n _ hres)).2
    have h1 : @Module.finrank K (DualResMod K) _ _ (Module.compHom _ (algebraMap K (DualNum K))) = 1 := by
      have : Module.compHom (DualResMod K) (algebraMap K (DualNum K)) =
          (inferInstance : Module K (DualResMod K)) := by
        ext c u; obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ u
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
        change Submodule.Quotient.mk (Ideal.Quotient.mk _ (Polynomial.C c * p)) =
          Submodule.Quotient.mk (Ideal.Quotient.mk _ (c • p))
        rw [Polynomial.smul_eq_C_mul]
      rw [this, (dualResModEquivK K).finrank_eq, Module.finrank_self]
    rw [h1] at hev
    obtain ⟨a, ha⟩ := hev; omega
  · intro n hres
    have hev := (dualNum_no_projRes n (DualResMod K) hres).2
    have h1 : @Module.finrank K (DualResMod K) _ _ (Module.compHom _ (algebraMap K (DualNum K))) = 1 := by
      have : Module.compHom (DualResMod K) (algebraMap K (DualNum K)) =
          (inferInstance : Module K (DualResMod K)) := by
        ext c u; obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ u
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
        change Submodule.Quotient.mk (Ideal.Quotient.mk _ (Polynomial.C c * p)) =
          Submodule.Quotient.mk (Ideal.Quotient.mk _ (c • p))
        rw [Polynomial.smul_eq_C_mul]
      rw [this, (dualResModEquivK K).finrank_eq, Module.finrank_self]
    rw [h1] at hev
    obtain ⟨a, ha⟩ := hev; omega
  · rintro ⟨χ, hR1, hadd⟩
    let i : DualResMod K →ₗ[DualNum K] DualNum K :=
      (Ideal.span ({dualX K} : Set (DualNum K))).liftQ
        (LinearMap.mulLeft (DualNum K) (dualX K)) (by
          intro r hr
          rw [Ideal.mem_span_singleton] at hr
          rcases hr with ⟨s, rfl⟩
          change dualX K * (dualX K * s) = 0
          rw [← mul_assoc, dualX_sq, zero_mul])
    let p : DualNum K →ₗ[DualNum K] DualResMod K :=
      (Ideal.span ({dualX K} : Set (DualNum K))).mkQ
    have hi_inj : Function.Injective i := by
      intro u v h
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ u
      obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      have hsub : dualX K * (r - s) = 0 := by
        have h' : i (Submodule.Quotient.mk r) - i (Submodule.Quotient.mk s) = 0 := sub_eq_zero.mpr h
        rwa [← map_sub] at h'
      obtain ⟨t, ht⟩ := ((dualResMod_exact K).1 (r - s)).mp hsub
      exact (Submodule.Quotient.eq _).mpr (Ideal.mem_span_singleton.mpr ⟨t, ht.symm⟩)
    have hp_surj : Function.Surjective p := Submodule.Quotient.mk_surjective _
    have hex : Function.Exact i p := by
      intro r
      constructor
      · intro hr
        obtain ⟨s, rfl⟩ := ((dualResMod_exact K).2 r).mp hr
        exact ⟨Submodule.Quotient.mk s, rfl⟩
      · rintro ⟨u, rfl⟩
        obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ u
        exact ((dualResMod_exact K).2 (dualX K * s)).mpr ⟨s, rfl⟩
    have h2 := hadd (DualResMod K) (DualNum K) (DualResMod K) inferInstance inferInstance inferInstance
      i p hi_inj hex hp_surj
    rw [hR1] at h2
    omega
  · infer_instance
  · intro n hres
    have hev := (node_modT_even n (NodeBranch K) (fun _ => nodeT_nzd_branch) hres).2
    letI : Module K (NodeBranch K) := Module.compHom _ (algebraMap K (NodeRing K))
    let ev0 : NodeRing K →ₐ[K] K :=
      Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![0, 0]) (by
        intro p hp; rw [Ideal.mem_span_singleton] at hp; rcases hp with ⟨q, rfl⟩; simp)
    have hev0_x : ev0 (nodeX K) = 0 := by change MvPolynomial.aeval ![0, 0] (MvPolynomial.X 0) = 0; simp
    have hev0_y : ev0 (nodeY K) = 0 := by change MvPolynomial.aeval ![0, 0] (MvPolynomial.X 1) = 0; simp
    have hev_ker : ∀ r : NodeRing K, ev0 r = 0 ↔
        r ∈ Ideal.span ({nodeX K, nodeY K} : Set (NodeRing K)) := by
      intro r
      constructor
      · intro h0
        obtain ⟨p, q, hr_eq, hq0⟩ := node_decomp r
        rw [hr_eq] at h0 ⊢
        have hp0 : p.coeff 0 = 0 := by
          rw [map_add, algHom_aeval, algHom_aeval,
              hev0_x, hev0_y, poly_aeval_zero, poly_aeval_zero, hq0, map_zero, add_zero] at h0
          simpa using h0
        obtain ⟨p', rfl⟩ := Polynomial.X_dvd_iff.mpr hp0
        obtain ⟨q', rfl⟩ := Polynomial.X_dvd_iff.mpr hq0
        let J : Ideal (NodeRing K) := Ideal.span {nodeX K, nodeY K}
        rw [map_mul, map_mul, Polynomial.aeval_X, Polynomial.aeval_X]
        exact J.add_mem (J.mul_mem_right _ (Ideal.subset_span (by simp)))
          (J.mul_mem_right _ (Ideal.subset_span (by simp)))
      · intro hr
        have hmem : r ∈ RingHom.ker ev0.toRingHom :=
          Ideal.span_le.mpr (by
            rintro _ (rfl | rfl)
            · exact hev0_x
            · exact hev0_y) hr
        exact hmem
    let evBFun : NodeBranch K → K := Quotient.lift ev0 (by
      intro r₁ r₂ hrel
      have hsub : r₁ - r₂ ∈ Ideal.span ({nodeX K} : Set (NodeRing K)) :=
        (Submodule.quotientRel_def _).mp hrel
      rw [Ideal.mem_span_singleton] at hsub
      rcases hsub with ⟨s, hs⟩
      have h0 : ev0 (r₁ - r₂) = 0 := by rw [hs, map_mul, hev0_x, zero_mul]
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0)
    let evB : NodeBranch K →ₗ[K] K :=
      { toFun := evBFun
        map_add' := fun u v => by
          obtain ⟨r₁, rfl⟩ := Submodule.Quotient.mk_surjective _ u
          obtain ⟨r₂, rfl⟩ := Submodule.Quotient.mk_surjective _ v
          exact map_add ev0 r₁ r₂
        map_smul' := fun c u => by
          obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ u
          change ev0 (algebraMap K (NodeRing K) c * r) = c • ev0 r
          rw [map_mul, AlgHom.commutes]; rfl }
    let fwd : (NodeBranch K ⧸ LinearMap.range (mulTLin (K := K) (NodeBranch K))) →ₗ[K] K :=
      (LinearMap.range (mulTLin (K := K) (NodeBranch K))).liftQ evB (by
        rintro _ ⟨m, rfl⟩
        obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ m
        change ev0 ((nodeX K - nodeY K) * r) = 0
        rw [map_mul, map_sub, hev0_x, hev0_y, sub_self, zero_mul])
    let eB : (NodeBranch K ⧸ LinearMap.range (mulTLin (K := K) (NodeBranch K))) ≃ₗ[K] K :=
      LinearEquiv.ofBijective fwd ⟨?_, ?_⟩
    · have h1 : Module.finrank K (NodeBranch K ⧸ LinearMap.range (mulTLin (K := K) (NodeBranch K))) = 1 := by
        rw [eB.finrank_eq, Module.finrank_self]
      rw [h1] at hev
      obtain ⟨a, ha⟩ := hev; omega
    · intro u v h
      obtain ⟨m₁, rfl⟩ := Submodule.Quotient.mk_surjective _ u
      obtain ⟨m₂, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      obtain ⟨r₁, rfl⟩ := Submodule.Quotient.mk_surjective _ m₁
      obtain ⟨r₂, rfl⟩ := Submodule.Quotient.mk_surjective _ m₂
      rw [Submodule.Quotient.eq]
      have hmem : r₁ - r₂ ∈ Ideal.span ({nodeX K, nodeY K} : Set (NodeRing K)) :=
        (hev_ker (r₁ - r₂)).mp (by
          rw [map_sub]
          exact sub_eq_zero.mpr (by exact h))
      rw [Ideal.mem_span_pair] at hmem
      rcases hmem with ⟨a, b, hab⟩
      refine ⟨Submodule.Quotient.mk (-b), ?_⟩
      change Submodule.Quotient.mk ((nodeX K - nodeY K) * (-b)) = Submodule.Quotient.mk (r₁ - r₂)
      rw [Submodule.Quotient.eq, ← hab,
          show (nodeX K - nodeY K) * (-b) - (a * nodeX K + b * nodeY K) =
            -(a + b) * nodeX K by ring]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · intro c
      refine ⟨Submodule.Quotient.mk (Submodule.Quotient.mk (algebraMap K (NodeRing K) c)), ?_⟩
      change ev0 (algebraMap K (NodeRing K) c) = c
      rw [AlgHom.commutes]; rfl
  · intro M _ _ hfin
    obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := Polynomial K) (M := M)
    let f : (Fin t.card → Polynomial K) →ₗ[Polynomial K] M :=
      Fintype.linearCombination (Polynomial K) (fun j : Fin t.card => (t.equivFin.symm j : M))
    have hsurj : Function.Surjective f := by
      intro x
      have hx : x ∈ Submodule.span (Polynomial K) (t : Set M) := by rw [ht]; trivial
      have hrange : LinearMap.range f = Submodule.span (Polynomial K) (t : Set M) := by
        rw [Fintype.range_linearCombination]
        congr 1; ext y
        constructor
        · rintro ⟨j, rfl⟩; exact (t.equivFin.symm j).2
        · intro hy; exact ⟨t.equivFin ⟨y, hy⟩, by simp⟩
      rwa [← hrange] at hx
    have hKfin : Module.Finite (Polynomial K) ↥(LinearMap.ker f) :=
      Module.Finite.of_fg_top (IsNoetherian.noetherian _)
    have : Module.Finite (Polynomial K) ↥(LinearMap.ker f) := hKfin
    have hKfree : Module.Free (Polynomial K) ↥(LinearMap.ker f) :=
      Module.free_of_finite_type_torsion_free' (R := Polynomial K) (M := ↥(LinearMap.ker f))
    letI : Module.Free (Polynomial K) ↥(LinearMap.ker f) := hKfree
    let b := Module.Free.chooseBasis (Polynomial K) ↥(LinearMap.ker f)
    have hfb : Finite (Module.Free.ChooseBasisIndex (Polynomial K) ↥(LinearMap.ker f)) :=
      Module.Finite.finite_basis b
    letI : Fintype (Module.Free.ChooseBasisIndex (Polynomial K) ↥(LinearMap.ker f)) :=
      Fintype.ofFinite _
    let eIdx := Fintype.equivFin (Module.Free.ChooseBasisIndex (Polynomial K) ↥(LinearMap.ker f))
    refine ⟨t.card, f, hsurj, Fintype.card _, ⟨
      (LinearEquiv.piCongrLeft' (Polynomial K) (fun _ => Polynomial K) eIdx).symm.trans
        ((Finsupp.linearEquivFunOnFinite (Polynomial K) (Polynomial K) _).symm.trans b.repr.symm)⟩⟩

import OMAStatements.S_arxiv_2505_21477
import Mathlib

open OMA.S_arxiv_2505_21477 MvPolynomial

private lemma qmap_sum_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (q : QuadraticForm K V) {n : ℕ} (u : Fin n → V) (y : Fin n → K) :
    q (∑ j : Fin n, y j • u j) =
      (∑ j : Fin n, q (u j) * (y j) ^ 2) +
      ∑ j : Fin n, ∑ k : Fin n, if j < k then QuadraticMap.polar q (u j) (u k) * (y j * y k) else 0 := by
  have hstep : ∀ s : Finset (Fin n),
      q (∑ j ∈ s, y j • u j) =
        (∑ j ∈ s, q (u j) * (y j) ^ 2) +
        ∑ j ∈ s, ∑ k ∈ s, if j < k then QuadraticMap.polar q (u j) (u k) * (y j * y k) else 0 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha,
        show q (y a • u a + ∑ j ∈ s, y j • u j) =
          q (y a • u a) + q (∑ j ∈ s, y j • u j) +
            QuadraticMap.polar q (y a • u a) (∑ j ∈ s, y j • u j) by
          simp [QuadraticMap.polar]]
      rw [ih, QuadraticMap.map_smul, smul_eq_mul, Finset.sum_insert ha, Finset.sum_insert ha]
      have hpol_sum : QuadraticMap.polar q (y a • u a) (∑ j ∈ s, y j • u j) =
          ∑ k ∈ s, QuadraticMap.polar q (u a) (u k) * (y a * y k) := by
        have hsum : ∀ t : Finset (Fin n),
            QuadraticMap.polar q (y a • u a) (∑ j ∈ t, y j • u j) =
              ∑ k ∈ t, QuadraticMap.polar q (u a) (u k) * (y a * y k) := by
          intro t; induction t using Finset.induction_on with
          | empty => simp
          | @insert b t hb iht =>
            rw [Finset.sum_insert hb, QuadraticMap.polar_add_right, iht, Finset.sum_insert hb,
              QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, smul_eq_mul, smul_eq_mul]
            ring
        exact hsum s
      rw [hpol_sum]
      have hsplit : ∑ k ∈ s, (if a < k then QuadraticMap.polar q (u a) (u k) * (y a * y k) else 0) +
          ∑ j ∈ s, (if j < a then QuadraticMap.polar q (u j) (u a) * (y j * y a) else 0) =
          ∑ k ∈ s, QuadraticMap.polar q (u a) (u k) * (y a * y k) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hne : a ≠ k := fun h => ha (h ▸ hk)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [if_pos hlt, if_neg (not_lt_of_gt hlt), add_zero]
        · rw [if_neg (not_lt_of_gt hgt), if_pos hgt, zero_add, QuadraticMap.polar_comm, mul_comm (y k)]
      have hrhs : ∑ j ∈ s, ∑ k ∈ insert a s, (if j < k then QuadraticMap.polar q (u j) (u k) * (y j * y k) else 0) =
          (∑ j ∈ s, if j < a then QuadraticMap.polar q (u j) (u a) * (y j * y a) else 0) +
          ∑ j ∈ s, ∑ k ∈ s, (if j < k then QuadraticMap.polar q (u j) (u k) * (y j * y k) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_insert ha
      rw [hrhs, Finset.sum_insert ha, if_neg (lt_irrefl a), zero_add]
      rw [← hsplit]
      ring
  exact hstep Finset.univ

private lemma exists_det_nonzero {K : Type*} [Field K] {n : ℕ}
    (l11 l12 l21 l22 : (Fin n → K) →ₗ[K] K)
    (hsm : ∀ s t : K, (s ≠ 0 ∨ t ≠ 0) →
      ∀ a b : K, (∀ y, a * (s * l11 y + t * l12 y) + b * (s * l21 y + t * l22 y) = 0) → a = 0 ∧ b = 0) :
    ∃ y : Fin n → K, l11 y * l22 y - l12 y * l21 y ≠ 0 := by
  by_contra hall; push Not at hall
  have hdet0 : ∀ y, l11 y * l22 y - l12 y * l21 y = 0 := hall
  -- First find y1 where not all four entries vanish
  have hex1 : ∃ y1, l11 y1 ≠ 0 ∨ l12 y1 ≠ 0 ∨ l21 y1 ≠ 0 ∨ l22 y1 ≠ 0 := by
    by_contra h0; push Not at h0
    have := hsm 1 0 (Or.inl one_ne_zero) 1 0 (fun y => by simp [(h0 y).1])
    exact one_ne_zero this.1
  obtain ⟨y1, hy1⟩ := hex1
  -- Reduce to the case l11 y1 ≠ 0 by swapping rows/cols
  have hred : ∀ (f11 f12 f21 f22 : (Fin n → K) →ₗ[K] K),
      (∀ s t : K, (s ≠ 0 ∨ t ≠ 0) →
        ∀ a b : K, (∀ y, a * (s * f11 y + t * f12 y) + b * (s * f21 y + t * f22 y) = 0) → a = 0 ∧ b = 0) →
      (∀ y, f11 y * f22 y - f12 y * f21 y = 0) →
      (∃ y1, f11 y1 ≠ 0) → False := by
    intro f11 f12 f21 f22 hf hdet ⟨y1, hy1⟩
    let c : K := f12 y1 / f11 y1
    let r : K := f21 y1 / f11 y1
    -- Column op: g_1 = f_1, g_2 = f_2 - c f_1; Row op: h_1 = g_1, h_2 = g_2 - r g_1
    let h11 : (Fin n → K) →ₗ[K] K := f11
    let h12 : (Fin n → K) →ₗ[K] K := f12 - c • f11
    let h21 : (Fin n → K) →ₗ[K] K := f21 - r • f11
    let h22 : (Fin n → K) →ₗ[K] K := (f22 - c • f21) - r • (f12 - c • f11)
    have hh_det : ∀ y, h11 y * h22 y - h12 y * h21 y = 0 := fun y => by
      have := hdet y
      dsimp only [h11, h12, h21, h22, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      linear_combination this
    have hh12_y1 : h12 y1 = 0 := by
      dsimp only [h12, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, c]
      field_simp [hy1]; ring
    have hh21_y1 : h21 y1 = 0 := by
      dsimp only [h21, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, r]
      field_simp [hy1]; ring
    have hh22_y1 : h22 y1 = 0 := by
      have := hh_det y1; rw [hh12_y1, hh21_y1] at this
      have : h11 y1 * h22 y1 = 0 := by linear_combination this
      exact (mul_eq_zero.mp this).resolve_left hy1
    have hh_sm : ∀ s t : K, (s ≠ 0 ∨ t ≠ 0) →
        ∀ a b : K, (∀ y, a * (s * h11 y + t * h12 y) + b * (s * h21 y + t * h22 y) = 0) → a = 0 ∧ b = 0 := by
      intro s t hst a b hab
      have hst' : s - c * t ≠ 0 ∨ t ≠ 0 := by
        by_contra h; push Not at h; rcases hst with hs | ht
        · exact hs (by linear_combination h.1 + c * h.2)
        · exact ht h.2
      have hpair := hf (s - c * t) t hst' (a - r * b) b fun y => by
        have := hab y
        dsimp only [h11, h12, h21, h22, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at this
        linear_combination this
      exact ⟨by linear_combination hpair.1 + r * hpair.2, hpair.2⟩
    by_cases h22z : ∃ y, h22 y ≠ 0
    · obtain ⟨y, hy⟩ := h22z
      have hd := hh_det (y1 + y)
      have hd' := hh_det y
      simp only [map_add, hh12_y1, hh21_y1, hh22_y1, zero_add] at hd
      have : h11 y1 * h22 y = 0 := by linear_combination hd - hd'
      exact hy ((mul_eq_zero.mp this).resolve_left hy1)
    · push Not at h22z
      have hprod0 : ∀ y, h12 y * h21 y = 0 := fun y => by
        have := hh_det y; rw [h22z y] at this; linear_combination -this
      have hex2 : ∃ y2, h12 y2 ≠ 0 := by
        by_contra h0; push Not at h0
        have := hh_sm 0 1 (Or.inr one_ne_zero) 1 0 (fun y => by simp [h0 y])
        exact one_ne_zero this.1
      have hex3 : ∃ y3, h21 y3 ≠ 0 := by
        by_contra h0; push Not at h0
        have := hh_sm 1 0 (Or.inl one_ne_zero) 0 1 (fun y => by simp [h0 y])
        exact one_ne_zero this.2
      obtain ⟨y2, hy2⟩ := hex2
      obtain ⟨y3, hy3⟩ := hex3
      have hy2' : h21 y2 = 0 := (mul_eq_zero.mp (hprod0 y2)).resolve_left hy2
      have hy3' : h12 y3 = 0 := (mul_eq_zero.mp (hprod0 y3)).resolve_right hy3
      have hsum := hprod0 (y2 + y3)
      simp only [map_add, hy2', hy3', add_zero, zero_add] at hsum
      exact mul_ne_zero hy2 hy3 hsum
  rcases hy1 with h | h | h | h
  · exact hred l11 l12 l21 l22 hsm hdet0 ⟨y1, h⟩
  · exact hred l12 l11 l22 l21
      (fun s t hst a b hab => hsm t s hst.symm a b fun y => by linear_combination hab y)
      (fun y => by linear_combination -(hdet0 y)) ⟨y1, h⟩
  · exact hred l21 l22 l11 l12
      (fun s t hst a b hab => (hsm s t hst b a fun y => by linear_combination hab y).symm)
      (fun y => by linear_combination -(hdet0 y)) ⟨y1, h⟩
  · exact hred l22 l21 l12 l11
      (fun s t hst a b hab => (hsm t s hst.symm b a fun y => by linear_combination hab y).symm)
      (fun y => by linear_combination hdet0 y) ⟨y1, h⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_21477.main := by
  intro K _ n q₁ q₂ L hfin hvan hsm
  have hdimV : Module.finrank K (Fin (n + 2) → K) = n + 2 := Module.finrank_fin_fun K
  -- Choose basis of L (size 2) and extend to basis of Fin (n + 2) → K
  let eL := Module.finBasisOfFinrankEq K L hfin
  let e1 : Fin (n + 2) → K := (eL 0).1
  let e2 : Fin (n + 2) → K := (eL 1).1
  have heL_ind : LinearIndependent K ![e1, e2] := by
    have hli : LinearIndependent K (fun i : Fin 2 => (eL i).1) :=
      eL.linearIndependent.map' L.subtype L.ker_subtype
    convert hli using 1; funext i; fin_cases i <;> rfl
  -- Take a complement W of L (dimension n)
  obtain ⟨W, hcomp⟩ := Submodule.exists_isCompl L
  have hdimW : Module.finrank K W = n := by
    have := Submodule.finrank_sup_add_finrank_inf_eq L W
    rw [hcomp.sup_eq_top, hcomp.inf_eq_bot, finrank_top, finrank_bot, hfin, hdimV] at this
    omega
  let bW := Module.finBasisOfFinrankEq K W hdimW
  let u : Fin n → (Fin (n + 2) → K) := fun j => (bW j).1
  -- Projection p : V →ₗ[K] (Fin n → K) via W-component in V = L ⊕ W
  let projW : (Fin (n + 2) → K) →ₗ[K] W := Submodule.projectionOnto W L hcomp.symm
  let p : (Fin (n + 2) → K) →ₗ[K] (Fin n → K) := bW.equivFun.toLinearMap.comp projW
  have hker : LinearMap.ker p = L := by
    ext v
    simp only [LinearMap.mem_ker, p, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      map_eq_zero_iff _ bW.equivFun.injective, projW]
    rw [← LinearMap.mem_ker, Submodule.ker_projectionOnto]
  have hp_e1 : p e1 = 0 := by rw [← LinearMap.mem_ker, hker]; exact (eL 0).2
  have hp_e2 : p e2 = 0 := by rw [← LinearMap.mem_ker, hker]; exact (eL 1).2
  have hp_u : ∀ j : Fin n, p (u j) = Pi.single j 1 := fun j => by
    have hw : projW (bW j).1 = bW j := Submodule.projectionOnto_apply_left hcomp.symm (bW j)
    dsimp only [p, u, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [hw]; funext k; simp [bW.equivFun_self, Pi.single_apply, eq_comm]
  have hsurj : Function.Surjective p := fun y =>
    ⟨∑ j : Fin n, y j • u j, by
      rw [map_sum]; funext k
      simp only [map_smul, hp_u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]⟩
  -- Decomposition of every v ∈ V as s e1 + t e2 + ∑ y_j u_j
  have hdecomp : ∀ v : Fin (n + 2) → K, ∃ s t : K,
      v = s • e1 + t • e2 + ∑ j : Fin n, p v j • u j := by
    intro v
    have hdiff : v - ∑ j : Fin n, p v j • u j ∈ L := by
      rw [← hker, LinearMap.mem_ker, map_sub, map_sum]
      funext k
      simp only [Pi.sub_apply, map_smul, hp_u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        sub_self, Pi.zero_apply]
    let c := eL.repr ⟨v - ∑ j : Fin n, p v j • u j, hdiff⟩
    refine ⟨c 0, c 1, ?_⟩
    have hsum := congrArg Subtype.val (eL.sum_repr ⟨v - ∑ j : Fin n, p v j • u j, hdiff⟩)
    rw [AddSubmonoid.coe_finsetSum, Fin.sum_univ_two] at hsum
    exact eq_add_of_sub_eq hsum.symm
  -- Linear forms l11, l12, l21, l22 and quadratic forms c1, c2 as homogeneous MvPolynomials
  let mkLin : (Fin (n + 2) → K) → QuadraticForm K (Fin (n + 2) → K) → MvPolynomial (Fin n) K :=
    fun e q => ∑ j : Fin n, C (QuadraticMap.polar q e (u j)) * X j
  let mkQuad : QuadraticForm K (Fin (n + 2) → K) → MvPolynomial (Fin n) K :=
    fun q => (∑ j : Fin n, C (q (u j)) * X j ^ 2) +
      ∑ j : Fin n, ∑ k : Fin n, if j < k then C (QuadraticMap.polar q (u j) (u k)) * (X j * X k) else 0
  let L11 := mkLin e1 q₁; let L12 := mkLin e2 q₁
  let L21 := mkLin e1 q₂; let L22 := mkLin e2 q₂
  let C1 := mkQuad q₁; let C2 := mkQuad q₂
  let D : MvPolynomial (Fin n) K := L11 * L22 - L12 * L21
  let S : MvPolynomial (Fin n) K := -(L22 * C1 - L12 * C2)
  let T : MvPolynomial (Fin n) K := -(-L21 * C1 + L11 * C2)
  let F : Fin (n + 2) → MvPolynomial (Fin n) K := fun i =>
    S * C (e1 i) + T * C (e2 i) + D * ∑ j : Fin n, X j * C (u j i)
  have hL_hom : ∀ e q, (mkLin e q).IsHomogeneous 1 := fun e q =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
      simpa using (MvPolynomial.isHomogeneous_C (σ := Fin n) (QuadraticMap.polar q e (u j))).mul
        (MvPolynomial.isHomogeneous_X K j)
  have hC_hom : ∀ q, (mkQuad q).IsHomogeneous 2 := fun q => by
    refine MvPolynomial.IsHomogeneous.add ?_ ?_
    · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
      simpa using (MvPolynomial.isHomogeneous_C (σ := Fin n) (q (u j))).mul
        ((MvPolynomial.isHomogeneous_X K j).pow 2)
    · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
        MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => ?_
      split_ifs
      · simpa using (MvPolynomial.isHomogeneous_C (σ := Fin n) (QuadraticMap.polar q (u j) (u k))).mul
          ((MvPolynomial.isHomogeneous_X K j).mul (MvPolynomial.isHomogeneous_X K k))
      · exact MvPolynomial.isHomogeneous_zero _ _ _
  have hD_hom : D.IsHomogeneous 2 :=
    ((hL_hom e1 q₁).mul (hL_hom e2 q₂)).sub ((hL_hom e2 q₁).mul (hL_hom e1 q₂))
  have hS_hom : S.IsHomogeneous 3 :=
    (((hL_hom e2 q₂).mul (hC_hom q₁)).sub ((hL_hom e2 q₁).mul (hC_hom q₂))).neg
  have hT_hom : T.IsHomogeneous 3 :=
    ((((hL_hom e1 q₂).neg).mul (hC_hom q₁)).add ((hL_hom e1 q₁).mul (hC_hom q₂))).neg
  have hF_hom : ∀ i, (F i).IsHomogeneous 3 := fun i => by
    have hsum_hom : (∑ j : Fin n, X j * C (u j i)).IsHomogeneous 1 :=
      IsHomogeneous.sum (Finset.univ) (fun j : Fin n => X j * C (u j i)) 1 fun j _ => by
        simpa using (isHomogeneous_X K j).mul (isHomogeneous_C (σ := Fin n) (u j i))
    exact ((hS_hom.mul (isHomogeneous_C _ _)).add (hT_hom.mul (isHomogeneous_C _ _))).add
      (hD_hom.mul hsum_hom)
  have heval_L : ∀ e q y, eval y (mkLin e q) = QuadraticMap.polar q e (∑ j : Fin n, y j • u j) := by
    intro e q y
    have hsum : ∀ t : Finset (Fin n),
        QuadraticMap.polar q e (∑ j ∈ t, y j • u j) =
          ∑ j ∈ t, QuadraticMap.polar q e (u j) * y j := by
      intro t; classical induction t using Finset.induction_on with
      | empty => simp
      | @insert b t hb iht =>
        rw [Finset.sum_insert hb, QuadraticMap.polar_add_right, iht, Finset.sum_insert hb,
          QuadraticMap.polar_smul_right, smul_eq_mul]; ring
    rw [hsum Finset.univ]
    simp only [mkLin, map_sum, map_mul, eval_C, eval_X]
  have heval_C : ∀ q y, eval y (mkQuad q) = q (∑ j : Fin n, y j • u j) := by
    intro q y
    rw [qmap_sum_eq]
    simp only [mkQuad, map_add, map_sum, apply_ite (eval y), map_mul, map_pow, map_zero, eval_C, eval_X]
  have hq_expand : ∀ (q : QuadraticForm K (Fin (n + 2) → K)), (∀ l ∈ L, q l = 0) →
      ∀ (s t : K) (y : Fin n → K),
        q (s • e1 + t • e2 + ∑ j : Fin n, y j • u j) =
          s * eval y (mkLin e1 q) + t * eval y (mkLin e2 q) + eval y (mkQuad q) := by
    intro q hq0 s t y
    have hL0 : q (s • e1 + t • e2) = 0 := hq0 _ (L.add_mem (L.smul_mem s (eL 0).2) (L.smul_mem t (eL 1).2))
    rw [show q (s • e1 + t • e2 + ∑ j : Fin n, y j • u j) =
      q (s • e1 + t • e2) + q (∑ j : Fin n, y j • u j) +
        QuadraticMap.polar q (s • e1 + t • e2) (∑ j : Fin n, y j • u j) by
      simp [QuadraticMap.polar]]
    rw [hL0, zero_add, QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_smul_left, smul_eq_mul, smul_eq_mul, heval_L, heval_L, heval_C]
    ring
  have hpolyMap_eq : ∀ y, polyMap F y =
      eval y S • e1 + eval y T • e2 + eval y D • ∑ j : Fin n, y j • u j := by
    intro y; funext i
    simp only [polyMap, F, map_add, map_mul, map_sum, eval_C, eval_X,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_comm (eval y _) _]
  have hD_ne : ∃ y, eval y D ≠ 0 := by
    let lin : (Fin (n + 2) → K) → QuadraticForm K (Fin (n + 2) → K) → ((Fin n → K) →ₗ[K] K) :=
      fun e q => { toFun := fun y => eval y (mkLin e q)
                   map_add' := fun y1 y2 => by
                     rw [heval_L, heval_L, heval_L]
                     simp_rw [Pi.add_apply, add_smul]
                     rw [Finset.sum_add_distrib, QuadraticMap.polar_add_right]
                   map_smul' := fun c y => by
                     rw [heval_L, heval_L]
                     simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul]
                     rw [← Finset.smul_sum, QuadraticMap.polar_smul_right, smul_eq_mul]; rfl }
    have hsm' : ∀ s t : K, (s ≠ 0 ∨ t ≠ 0) → ∀ a b : K,
        (∀ y, a * (s * lin e1 q₁ y + t * lin e2 q₁ y) + b * (s * lin e1 q₂ y + t * lin e2 q₂ y) = 0) →
        a = 0 ∧ b = 0 := by
      intro s t hst a b hab
      have hl_mem : s • e1 + t • e2 ∈ L := L.add_mem (L.smul_mem s (eL 0).2) (L.smul_mem t (eL 1).2)
      have hl_ne : s • e1 + t • e2 ≠ 0 := fun hz => by
        have hlc : ∑ i : Fin 2, (![s, t] i) • (eL i).1 = 0 := by simpa [Fin.sum_univ_two, e1, e2] using hz
        have := Fintype.linearIndependent_iff.mp (eL.linearIndependent.map' L.subtype L.ker_subtype) ![s, t] hlc
        rcases hst with hs | ht
        · exact hs (this 0)
        · exact ht (this 1)
      refine hsm (s • e1 + t • e2) hl_mem hl_ne a b fun w => ?_
      obtain ⟨s', t', hw⟩ := hdecomp w
      have hpol0 : ∀ q : QuadraticForm K (Fin (n + 2) → K), (∀ l ∈ L, q l = 0) →
          ∀ l1 l2, l1 ∈ L → l2 ∈ L → QuadraticMap.polar q l1 l2 = 0 := fun q hq0 l1 l2 hl1 hl2 => by
        simp [QuadraticMap.polar, hq0 _ (L.add_mem hl1 hl2), hq0 l1 hl1, hq0 l2 hl2]
      have hl'_mem : s' • e1 + t' • e2 ∈ L := L.add_mem (L.smul_mem s' (eL 0).2) (L.smul_mem t' (eL 1).2)
      have hp1 : QuadraticMap.polar q₁ (s • e1 + t • e2) w =
          s * lin e1 q₁ (p w) + t * lin e2 q₁ (p w) := by
        calc QuadraticMap.polar q₁ (s • e1 + t • e2) w
            = QuadraticMap.polar q₁ (s • e1 + t • e2) (s' • e1 + t' • e2 + ∑ j, p w j • u j) := by conv_lhs => rw [hw]
          _ = QuadraticMap.polar q₁ (s • e1 + t • e2) (s' • e1 + t' • e2) +
              QuadraticMap.polar q₁ (s • e1 + t • e2) (∑ j, p w j • u j) := QuadraticMap.polar_add_right _ _ _ _
          _ = s * lin e1 q₁ (p w) + t * lin e2 q₁ (p w) := by
              rw [hpol0 q₁ (fun l hl => (hvan l hl).1) _ _ hl_mem hl'_mem, zero_add,
                QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
                QuadraticMap.polar_smul_left, smul_eq_mul, smul_eq_mul, ← heval_L, ← heval_L]
              rfl
      have hp2 : QuadraticMap.polar q₂ (s • e1 + t • e2) w =
          s * lin e1 q₂ (p w) + t * lin e2 q₂ (p w) := by
        calc QuadraticMap.polar q₂ (s • e1 + t • e2) w
            = QuadraticMap.polar q₂ (s • e1 + t • e2) (s' • e1 + t' • e2 + ∑ j, p w j • u j) := by conv_lhs => rw [hw]
          _ = QuadraticMap.polar q₂ (s • e1 + t • e2) (s' • e1 + t' • e2) +
              QuadraticMap.polar q₂ (s • e1 + t • e2) (∑ j, p w j • u j) := QuadraticMap.polar_add_right _ _ _ _
          _ = s * lin e1 q₂ (p w) + t * lin e2 q₂ (p w) := by
              rw [hpol0 q₂ (fun l hl => (hvan l hl).2) _ _ hl_mem hl'_mem, zero_add,
                QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
                QuadraticMap.polar_smul_left, smul_eq_mul, smul_eq_mul, ← heval_L, ← heval_L]
              rfl
      rw [hp1, hp2]; exact hab (p w)
    obtain ⟨y, hy⟩ := exists_det_nonzero (lin e1 q₁) (lin e2 q₁) (lin e1 q₂) (lin e2 q₂) hsm'
    exact ⟨y, by
      show eval y (L11 * L22 - L12 * L21) ≠ 0
      rw [map_sub, map_mul, map_mul]; exact hy⟩
  refine ⟨p, F, D, hker, hsurj, hF_hom, hD_hom, hD_ne, ?_, ?_⟩
  · intro y
    rw [hpolyMap_eq]
    have hL_scale : ∀ e q, eval (eval y D • y) (mkLin e q) = eval y D * eval y (mkLin e q) := fun e q => by
      simp only [mkLin, map_sum, map_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hC_scale : ∀ q, eval (eval y D • y) (mkQuad q) = (eval y D) ^ 2 * eval y (mkQuad q) := fun q => by
      simp only [mkQuad, map_add, map_sum, apply_ite (eval _), map_mul, map_pow, map_zero, eval_C, eval_X,
        Pi.smul_apply, smul_eq_mul]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => by ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    have hsm_sum : eval y D • ∑ j : Fin n, y j • u j = ∑ j : Fin n, (eval y D • y) j • u j := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul, smul_smul]
    have hq1 : q₁ (eval y S • e1 + eval y T • e2 + eval y D • ∑ j : Fin n, y j • u j) = 0 := by
      rw [hsm_sum, hq_expand q₁ (fun l hl => (hvan l hl).1), hL_scale, hL_scale, hC_scale]
      have hS' : eval y S = -(eval y L22 * eval y C1 - eval y L12 * eval y C2) := by
        simp only [S, map_neg, map_sub, map_mul]
      have hT' : eval y T = -(-eval y L21 * eval y C1 + eval y L11 * eval y C2) := by
        simp only [T, map_neg, map_add, map_mul]
      have hD' : eval y D = eval y L11 * eval y L22 - eval y L12 * eval y L21 := by
        simp only [D, map_sub, map_mul]
      rw [hS', hT', hD']; ring
    have hq2 : q₂ (eval y S • e1 + eval y T • e2 + eval y D • ∑ j : Fin n, y j • u j) = 0 := by
      rw [hsm_sum, hq_expand q₂ (fun l hl => (hvan l hl).2), hL_scale, hL_scale, hC_scale]
      have hS' : eval y S = -(eval y L22 * eval y C1 - eval y L12 * eval y C2) := by
        simp only [S, map_neg, map_sub, map_mul]
      have hT' : eval y T = -(-eval y L21 * eval y C1 + eval y L11 * eval y C2) := by
        simp only [T, map_neg, map_add, map_mul]
      have hD' : eval y D = eval y L11 * eval y L22 - eval y L12 * eval y L21 := by
        simp only [D, map_sub, map_mul]
      rw [hS', hT', hD']; ring
    refine ⟨hq1, hq2, ?_⟩
    rw [map_add, map_add, map_smul, map_smul, map_smul, hp_e1, hp_e2, smul_zero, smul_zero,
      add_zero, zero_add, map_sum]
    congr 1; funext k
    simp only [map_smul, hp_u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · intro v hq1 hq2
    obtain ⟨s, t, hv⟩ := hdecomp v
    have he1 := hv ▸ hq1
    have he2 := hv ▸ hq2
    rw [hq_expand q₁ (fun l hl => (hvan l hl).1)] at he1
    rw [hq_expand q₂ (fun l hl => (hvan l hl).2)] at he2
    have hS' : eval (p v) S = -(eval (p v) L22 * eval (p v) C1 - eval (p v) L12 * eval (p v) C2) := by
      simp only [S, map_neg, map_sub, map_mul]
    have hT' : eval (p v) T = -(-eval (p v) L21 * eval (p v) C1 + eval (p v) L11 * eval (p v) C2) := by
      simp only [T, map_neg, map_add, map_mul]
    have hD' : eval (p v) D = eval (p v) L11 * eval (p v) L22 - eval (p v) L12 * eval (p v) L21 := by
      simp only [D, map_sub, map_mul]
    have hS_eq : eval (p v) S = eval (p v) D * s := by
      rw [hS', hD']
      linear_combination -(eval (p v) L22) * he1 + (eval (p v) L12) * he2
    have hT_eq : eval (p v) T = eval (p v) D * t := by
      rw [hT', hD']
      linear_combination (eval (p v) L21) * he1 - (eval (p v) L11) * he2
    rw [hpolyMap_eq, hS_eq, hT_eq, ← smul_smul, ← smul_smul, ← smul_add, ← smul_add, ← hv]

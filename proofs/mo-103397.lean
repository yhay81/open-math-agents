import OMAStatements.S_mo_103397
import Mathlib

open CategoryTheory Limits Pretriangulated OMA.S_mo_103397

private noncomputable def wCross : Cross → Bool → R
  | .pos, b => wt true b
  | .neg, b => wt false b
  | .dbl, b => wt true b - wt false b

private lemma euler_formula {C : Type} [Category C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {χ : C → R} (hadd : ∀ T ∈ distTriang C, χ T.obj₂ = χ T.obj₁ + χ T.obj₃)
    {N : ℕ} {loops : (Fin N → Bool) → ℕ} (Q : Categorification C χ loops)
    (σ : Fin N → Cross) :
    χ (Q.K σ) = ∑ s : Fin N → Bool, (∏ i : Fin N, wCross (σ i) (s i)) * δ ^ loops s := by
  suffices h : ∀ k : ℕ, ∀ σ : Fin N → Cross,
      (Finset.univ.filter fun i => σ i = .dbl).card = k →
      χ (Q.K σ) = ∑ s : Fin N → Bool, (∏ i : Fin N, wCross (σ i) (s i)) * δ ^ loops s from
    h _ σ rfl
  intro k
  induction k with
  | zero =>
    intro σ hk
    have hnodbl : ∀ i : Fin N, σ i ≠ .dbl := fun i hi => by
      have hmem : i ∈ Finset.univ.filter (fun j => σ j = .dbl) := by simp [hi]
      rw [Finset.card_eq_zero.mp hk] at hmem
      simp at hmem
    let sgn : Fin N → Bool := fun i => match σ i with | .pos => true | .neg => false | .dbl => false
    have hσ_eq : σ = fun i => Cross.ofSign (sgn i) := by
      funext i; cases h : σ i with
      | pos => simp [sgn, h, Cross.ofSign]
      | neg => simp [sgn, h, Cross.ofSign]
      | dbl => exact (hnodbl i h).elim
    rw [hσ_eq, Q.euler sgn]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    cases h : sgn i <;> simp only [h, Cross.ofSign, wCross]
  | succ k ih =>
    intro σ hk
    have hne : (Finset.univ.filter fun i => σ i = .dbl).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨i0, hi0⟩ := hne
    have hσi0 : σ i0 = .dbl := (Finset.mem_filter.mp hi0).2
    obtain ⟨f, g, h, hT⟩ := Q.cone σ i0 hσi0
    have hrel : χ (Q.K σ) = χ (Q.K (Function.update σ i0 .pos)) - χ (Q.K (Function.update σ i0 .neg)) := by
      have := hadd (Triangle.mk f g h) hT
      exact eq_sub_of_add_eq' this.symm
    have hcard_upd : ∀ c : Cross, c ≠ .dbl →
        (Finset.univ.filter fun i => Function.update σ i0 c i = .dbl).card = k := by
      intro c hc
      have heq : (Finset.univ.filter fun i => Function.update σ i0 c i = .dbl) =
          (Finset.univ.filter fun i => σ i = .dbl).erase i0 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hi : i = i0
        · subst hi; simp [hc]
        · simp [hi]
      rw [heq, Finset.card_erase_of_mem hi0, hk]; omega
    rw [hrel, ih _ (hcard_upd .pos (by decide)), ih _ (hcard_upd .neg (by decide)),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← sub_mul]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ (fun i => wCross (Function.update σ i0 .pos i) (s i)) (Finset.mem_univ i0),
        ← Finset.mul_prod_erase Finset.univ (fun i => wCross (Function.update σ i0 .neg i) (s i)) (Finset.mem_univ i0),
        ← Finset.mul_prod_erase Finset.univ (fun i => wCross (σ i) (s i)) (Finset.mem_univ i0)]
    have hrest : ∀ c : Cross,
        ∏ i ∈ Finset.univ.erase i0, wCross (Function.update σ i0 c i) (s i) =
        ∏ i ∈ Finset.univ.erase i0, wCross (σ i) (s i) := fun c =>
      Finset.prod_congr rfl fun i hi => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [hrest .pos, hrest .neg, Function.update_self, Function.update_self, hσi0, ← sub_mul]
    rfl

private lemma T_mul (a b : ℤ) : A a * A b = A (a + b) := by
  change (AddMonoidAlgebra.single a (1 : ℤ) : AddMonoidAlgebra ℤ ℤ) *
    AddMonoidAlgebra.single b (1 : ℤ) = AddMonoidAlgebra.single (a + b) 1
  rw [AddMonoidAlgebra.single_mul_single, mul_one]

private lemma coeff_A (n k : ℤ) : (A n).coeff k = if n = k then 1 else 0 := by
  change (AddMonoidAlgebra.single n (1 : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff k = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma coeff_T_pow_le {p : R} {d : ℤ} (h : ∀ k : ℤ, d < k → p.coeff k = 0)
    (m : ℕ) (k : ℤ) (hk : (m : ℤ) * d < k) : (p ^ m).coeff k = 0 := by
  induction m generalizing k with
  | zero =>
    rw [pow_zero]
    have hne : (0 : ℤ) ≠ k := by simp at hk; omega
    have h1 : (1 : R) = A 0 := (LaurentPolynomial.T_zero).symm
    rw [h1, coeff_A, if_neg hne]
  | succ m ih =>
    rw [pow_succ, AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hsum : a + b = k
    · by_cases ha_gt : (m : ℤ) * d < a
      · simp [ih a ha_gt]
      · have hb_gt : d < b := by
          have : ((m + 1 : ℕ) : ℤ) * d = (m : ℤ) * d + d := by push_cast; ring
          omega
        simp [h b hb_gt]
    · simp [hsum]

private lemma coeff_mul_max {p q : R} {dp dq : ℤ}
    (hp : ∀ k : ℤ, dp < k → p.coeff k = 0)
    (hq : ∀ k : ℤ, dq < k → q.coeff k = 0) :
    (p * q).coeff (dp + dq) = p.coeff dp * q.coeff dq := by
  rw [AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum]
  have h1 : ∀ a ∈ p.coeff.support,
      ∑ b ∈ q.coeff.support, (if a + b = dp + dq then p.coeff a * q.coeff b else 0) =
      if a = dp then p.coeff dp * q.coeff dq else 0 := by
    intro a ha
    by_cases h : a = dp
    · subst h
      rw [if_pos rfl]
      by_cases hdq : dq ∈ q.coeff.support
      · rw [Finset.sum_eq_single dq]
        · simp
        · intro b _ hb; rw [if_neg (by omega)]
        · intro h; exact (h hdq).elim
      · have hq0 : q.coeff dq = 0 := by
          simpa [Finsupp.mem_support_iff] using hdq
        rw [hq0, mul_zero]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hne : b ≠ dq := fun heq => hdq (heq ▸ hb)
        rw [if_neg (by omega)]
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hab : a + b = dp + dq
      · have ha_le : a ≤ dp := by
          by_contra hgt; push Not at hgt
          exact (Finsupp.mem_support_iff.mp ha) (hp a hgt)
        have hb_gt : dq < b := by omega
        rw [if_pos hab, hq b hb_gt, mul_zero]
      · rw [if_neg hab]
  rw [Finset.sum_congr rfl h1]
  by_cases hdp : dp ∈ p.coeff.support
  · simp [hdp]
  · have hp0 : p.coeff dp = 0 := by simpa [Finsupp.mem_support_iff] using hdp
    simp [hdp, hp0]

private lemma coeff_T_mul (d : ℤ) (p : R) (k : ℤ) : (A d * p).coeff k = p.coeff (k - d) := by
  rw [AddMonoidAlgebra.coeff_mul]
  change (Finsupp.single d (1 : ℤ)).sum
    (fun m₁ r₁ => p.coeff.sum fun m₂ r₂ => if m₁ + m₂ = k then r₁ * r₂ else 0) = p.coeff (k - d)
  rw [Finsupp.sum_single_index (by simp)]
  simp only [one_mul, Finsupp.sum]
  by_cases hmem : k - d ∈ p.coeff.support
  · rw [Finset.sum_eq_single (k - d)]
    · simp
    · intro b _ hb; rw [if_neg (by omega)]
    · intro h; exact (h hmem).elim
  · have hp0 : p.coeff (k - d) = 0 := by simpa [Finsupp.mem_support_iff] using hmem
    rw [hp0]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hne : b ≠ k - d := fun heq => hmem (heq ▸ hb)
    rw [if_neg (by omega)]

private lemma coeff_pow_max {p : R} {d : ℤ} (h : ∀ k : ℤ, d < k → p.coeff k = 0) (m : ℕ) :
    (p ^ m).coeff ((m : ℤ) * d) = (p.coeff d) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, show ((0 : ℕ) : ℤ) * d = 0 by simp,
      show (1 : R) = A 0 from (LaurentPolynomial.T_zero).symm, coeff_A, if_pos rfl]
  | succ m ih =>
    rw [pow_succ, pow_succ, show ((m + 1 : ℕ) : ℤ) * d = (m : ℤ) * d + d by push_cast; ring,
      coeff_mul_max (coeff_T_pow_le h m) h, ih]

private lemma sum_prod_bool {N : ℕ} (f : Fin N → Bool → R) :
    ∑ s : Fin N → Bool, ∏ i : Fin N, f i (s i) = ∏ i : Fin N, (f i false + f i true) := by
  have := (Fintype.prod_sum f).symm
  convert this using 2 with i
  exact (add_comm (f i false) (f i true)).trans (Fintype.sum_bool (f i)).symm

theorem OMA.solution : type_of% @OMA.S_mo_103397.main := by
  intro C _ _ _ _ _ _ χ hadd
  refine ⟨?_, ?_⟩
  · intro N loops Q σ
    rw [euler_formula hadd Q σ]
    have hdvd_dbl : ∀ b : Bool, (A 4 - 1) ∣ wCross .dbl b := fun b => by
      cases b
      · refine ⟨A (-2), ?_⟩
        simp only [wCross, wt, T_mul]; ring_nf
        simp only [sub_mul, one_mul, T_mul]; norm_num; abel
      · refine ⟨1 + A (-4), ?_⟩
        simp only [wCross, wt, T_mul]; ring_nf
        simp only [sub_mul, mul_add, mul_one, one_mul, T_mul]; norm_num; abel
    refine Finset.dvd_sum fun s _ => ?_
    refine dvd_mul_of_dvd_left ?_ _
    let D := Finset.univ.filter fun i : Fin N => σ i = .dbl
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N => σ i = .dbl)]
    refine dvd_mul_of_dvd_left ?_ _
    have hpow : (A 4 - 1) ^ D.card = ∏ _i ∈ D, (A 4 - 1) := by simp
    rw [hpow]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
    exact hdvd_dbl (s i)
  · intro m
    have hcard : (Finset.univ.filter fun i : Fin (2 * m + 1) => singularKnot m i = .dbl).card = m := by
      have heq : (Finset.univ.filter fun i : Fin (2 * m + 1) => singularKnot m i = .dbl) =
          (Finset.range m).attach.image fun j => ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, singularKnot,
          Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        constructor
        · intro hi
          by_cases hlt : i.1 < m
          · exact ⟨i.1, hlt, Fin.ext rfl⟩
          · simp [hlt] at hi
        · rintro ⟨j, hj, rfl⟩; simp [hj]
      rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    refine ⟨hcard, fun Q => ?_⟩
    have hχ_eq : χ (Q.K (singularKnot m)) =
        (A (-6) - A 6) ^ m * (A (-6)) ^ (m + 1) +
        (δ ^ 2 - 1) * ((A 2 - A (-2)) ^ m * (-A (-2)) ^ (m + 1)) := by
      rw [euler_formula hadd Q (singularKnot m)]
      have hterm : ∀ s : Fin (2 * m + 1) → Bool,
          (∏ i, wCross (singularKnot m i) (s i)) * δ ^ braidLoops (2 * m + 1) s =
          (∏ i, wCross (singularKnot m i) (s i) * (if s i then δ else 1)) +
          (if s = fun _ => false then (δ ^ 2 - 1) * ∏ i, wCross (singularKnot m i) false else 0) := by
        intro s
        by_cases hs : s = fun _ => false
        · subst hs
          have hb : braidLoops (2 * m + 1) (fun _ => false) = 2 := by simp [braidLoops]
          rw [hb, if_pos rfl]
          simp; ring
        · have hex : ∃ i, s i = true := by
            by_contra h; push Not at h
            exact hs (funext fun i => by cases hsi : s i <;> simp_all)
          have hb : braidLoops (2 * m + 1) s = (Finset.univ.filter fun i => s i = true).card := by
            simp only [braidLoops]
            rw [if_neg (by intro hall; obtain ⟨i, hi⟩ := hex; simp [hall i] at hi)]
          rw [hb, if_neg hs, add_zero, Finset.prod_mul_distrib]
          congr 1
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
      rw [if_pos (Finset.mem_univ _),
        sum_prod_bool (fun i b => wCross (singularKnot m i) b * if b = true then δ else 1)]
      have hf_dbl : wCross .dbl false + wCross .dbl true * δ = A (-6) - A 6 := by
        simp only [wCross, wt, δ, sub_mul, mul_sub, mul_neg, neg_mul, T_mul]
        norm_num
        abel
      have hf_pos : wCross .pos false + wCross .pos true * δ = A (-6) := by
        simp only [wCross, wt, δ, mul_sub, mul_neg, neg_mul, T_mul]
        norm_num
      have hf0_dbl : wCross .dbl false = A 2 - A (-2) := by
        simp only [wCross, wt, neg_mul, T_mul]
        norm_num
        abel
      have hf0_pos : wCross .pos false = -A (-2) := by
        simp only [wCross, wt, neg_mul, T_mul]
        norm_num
      have hcard_not : (Finset.univ.filter fun i : Fin (2 * m + 1) => ¬ i.1 < m).card = m + 1 := by
        have hsum := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin (2 * m + 1)))) (p := fun i => i.1 < m)
        have hlt_c : (Finset.univ.filter fun i : Fin (2 * m + 1) => i.1 < m).card = m := by
          convert hcard using 2
          ext i; simp [singularKnot]
        rw [Finset.card_univ, Fintype.card_fin, hlt_c] at hsum; omega
      have hprod_split : ∀ g : Cross → R,
          ∏ i : Fin (2 * m + 1), g (singularKnot m i) = g .dbl ^ m * g .pos ^ (m + 1) := fun g => by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (2 * m + 1) => i.1 < m)]
        congr 1
        · rw [Finset.prod_congr rfl (g := fun _ => g .dbl) fun i hi => by
            simp [singularKnot, (Finset.mem_filter.mp hi).2]]
          rw [Finset.prod_const]
          congr 1
          convert hcard using 2; ext i; simp [singularKnot]
        · rw [Finset.prod_congr rfl (g := fun _ => g .pos) fun i hi => by
            simp [singularKnot, (Finset.mem_filter.mp hi).2]]
          rw [Finset.prod_const, hcard_not]
      congr 1
      · have := hprod_split (fun c => wCross c false + wCross c true * δ)
        rw [hf_dbl, hf_pos] at this
        convert this using 1
        refine Finset.prod_congr rfl fun i _ => by simp
      · congr 1
        have := hprod_split (fun c => wCross c false)
        rw [hf0_dbl, hf0_pos] at this
        exact this
    have hcoeff_ne : (χ (Q.K (singularKnot m))).coeff 2 ≠ 0 := by
      rw [hχ_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      have hApow : ∀ (d : ℤ) (k : ℕ), (A d : R) ^ k = A (d * (k : ℤ)) := fun d k => by
        induction k with
        | zero => simp [LaurentPolynomial.T_zero]
        | succ k ih => rw [pow_succ, ih, T_mul]; congr 1; push_cast; ring
      have h1_zero : ((A (-6) - A 6) ^ m * (A (-6)) ^ (m + 1)).coeff 2 = 0 := by
        have hp1 : ∀ k : ℤ, 6 < k → (A (-6) - A 6 : R).coeff k = 0 := fun k hk => by
          rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_A, coeff_A,
            if_neg (by omega), if_neg (by omega), sub_self]
        rw [hApow (-6) (m + 1), mul_comm, coeff_T_mul]
        exact coeff_T_pow_le hp1 m _ (by push_cast; omega)
      have h2_val : ((δ ^ 2 - 1) * ((A 2 - A (-2)) ^ m * (-A (-2)) ^ (m + 1))).coeff 2 = (-1 : ℤ) ^ (m + 1) := by
        have hδ : δ ^ 2 - 1 = A 4 + 1 + A (-4) := by
          simp only [δ]; ring_nf
          simp only [T_mul]; norm_num
        have hneg_pow : (-A (-2) : R) ^ (m + 1) = (-1 : ℤ) ^ (m + 1) • A (-2 * ((m + 1 : ℕ) : ℤ)) := by
          rw [neg_eq_neg_one_mul, mul_pow, hApow (-2) (m + 1)]
          simp [Algebra.smul_def]
        rw [hδ, hneg_pow, show (A 4 + 1 + A (-4)) * ((A 2 - A (-2)) ^ m * ((-1 : ℤ) ^ (m + 1) • A (-2 * ((m + 1 : ℕ) : ℤ)))) =
          (-1 : ℤ) ^ (m + 1) • (A (-2 * ((m + 1 : ℕ) : ℤ)) * ((A 4 + 1 + A (-4)) * (A 2 - A (-2)) ^ m)) by
            simp [Algebra.smul_def]; ring]
        rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_T_mul,
          show (2 : ℤ) - -2 * ↑(m + 1) = 4 + ↑m * 2 by push_cast; ring]
        have hpA : ∀ k : ℤ, 4 < k → (A 4 + 1 + A (-4) : R).coeff k = 0 := fun k hk => by
          rw [show (1 : R) = A 0 from (LaurentPolynomial.T_zero).symm]
          rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply,
            coeff_A, coeff_A, coeff_A, if_neg (by omega), if_neg (by omega), if_neg (by omega), add_zero, add_zero]
        have hpB : ∀ k : ℤ, 2 < k → (A 2 - A (-2) : R).coeff k = 0 := fun k hk => by
          rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_A, coeff_A,
            if_neg (by omega), if_neg (by omega), sub_self]
        rw [coeff_mul_max hpA (coeff_T_pow_le hpB m), coeff_pow_max hpB m]
        have hA4 : (A 4 + 1 + A (-4) : R).coeff 4 = 1 := by
          rw [show (1 : R) = A 0 from (LaurentPolynomial.T_zero).symm]
          rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply,
            coeff_A, coeff_A, coeff_A]
          norm_num
        have hB2 : (A 2 - A (-2) : R).coeff 2 = 1 := by
          rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_A, coeff_A]
          norm_num
        rw [hA4, hB2, one_pow, one_mul]
        exact mul_one _
      rw [h1_zero, zero_add, h2_val]
      exact pow_ne_zero (m + 1) (by decide)
    have hχ_ne : χ (Q.K (singularKnot m)) ≠ 0 := fun h0 => hcoeff_ne (by rw [h0]; rfl)
    refine ⟨hχ_ne, fun hz => hχ_ne ?_⟩
    have h0_zero : ∀ Z : C, IsZero Z → χ Z = 0 := fun Z hZ => by
      have hT := hadd (Triangle.mk (0 : Z ⟶ Z) (0 : Z ⟶ Z) (0 : Z ⟶ Z⟦(1 : ℤ)⟧))
        (isomorphic_distinguished _ (contractible_distinguished Z) _
          (Triangle.isoMk _ _ (Iso.refl Z) (Iso.refl Z) hZ.isoZero
            (hZ.eq_of_src _ _) (hZ.eq_of_src _ _) (hZ.eq_of_src _ _)))
      exact add_left_cancel (hT.symm.trans (add_zero (χ Z)).symm)
    exact h0_zero _ hz

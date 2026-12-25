import OMAStatements.S_mo_478726

open LaurentPolynomial OMA.S_mo_478726

private lemma inShift_coeff_neg {c : ℤ} {g : ℤ[T;T⁻¹]} (hg : InShift c g) {k : ℤ} (hk : k < 0) :
    g.coeff k = 0 := by
  obtain ⟨G, rfl, _⟩ := hg
  have h : ∀ P : Polynomial ℤ, (Polynomial.toLaurent P).coeff k = 0 := fun P => by
    induction P using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [map_add]
      exact (show ((Polynomial.toLaurent a) + (Polynomial.toLaurent b)).coeff k =
        (Polynomial.toLaurent a).coeff k + (Polynomial.toLaurent b).coeff k from rfl) ▸ by rw [ha, hb, add_zero]
    | monomial n r =>
      rw [Polynomial.toLaurent_C_mul_T, ← single_eq_C_mul_T]
      change (Finsupp.single (n : ℤ) r : ℤ →₀ ℤ) k = 0
      simp [show (n : ℤ) ≠ k by omega]
  exact h G

private lemma inShift_coeff_zero {c : ℤ} {g : ℤ[T;T⁻¹]} (hg : InShift c g) :
    g.coeff 0 = c := by
  obtain ⟨G, rfl, h0⟩ := hg
  rw [← h0]
  have h : ∀ P : Polynomial ℤ, (Polynomial.toLaurent P).coeff 0 = P.coeff 0 := fun P => by
    induction P using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [map_add, Polynomial.coeff_add]
      exact (show ((Polynomial.toLaurent a) + (Polynomial.toLaurent b)).coeff 0 =
        (Polynomial.toLaurent a).coeff 0 + (Polynomial.toLaurent b).coeff 0 from rfl) ▸ by rw [ha, hb]
    | monomial n r =>
      rw [Polynomial.toLaurent_C_mul_T, ← single_eq_C_mul_T, Polynomial.coeff_monomial]
      change (Finsupp.single (n : ℤ) r : ℤ →₀ ℤ) 0 = if n = 0 then r else 0
      simp [Finsupp.single_apply]
  exact h G

private lemma coeff_C_mul_T_mul (a : ℤ) (r : ℤ) (q : ℤ[T;T⁻¹]) (k : ℤ) :
    (LaurentPolynomial.C r * T a * q).coeff k = r * q.coeff (k - a) := by
  induction q using LaurentPolynomial.induction_on' with
  | add x y hx hy =>
    rw [mul_add]
    change (LaurentPolynomial.C r * T a * x).coeff k + (LaurentPolynomial.C r * T a * y).coeff k =
      r * (x.coeff (k - a) + y.coeff (k - a))
    rw [hx, hy, mul_add]
  | C_mul_T b s =>
    have hmul : LaurentPolynomial.C r * T a * (LaurentPolynomial.C s * T b) =
        LaurentPolynomial.C (r * s) * T (a + b) := by
      rw [mul_assoc, ← mul_assoc (T a), T_mul, mul_assoc (LaurentPolynomial.C s), ← T_add,
        ← mul_assoc, ← map_mul]
    rw [hmul, ← single_eq_C_mul_T, ← single_eq_C_mul_T]
    change (Finsupp.single (a + b) (r * s) : ℤ →₀ ℤ) k = r * (Finsupp.single b s : ℤ →₀ ℤ) (k - a)
    simp only [Finsupp.single_apply]
    by_cases h : b = k - a
    · subst h; simp [show a + (k - a) = k by omega]
    · have h' : a + b ≠ k := fun heq => h (by omega)
      simp [h, h']

private lemma coeff_mul_sum_eq (p q : ℤ[T;T⁻¹]) (k : ℤ) :
    (p * q).coeff k = ∑ i ∈ p.coeff.support, p.coeff i * q.coeff (k - i) := by
  have hp_eq : p = ∑ i ∈ p.coeff.support, LaurentPolynomial.C (p.coeff i) * T i := by
    apply LaurentPolynomial.ext; intro m
    have hcs : ∀ (s : Finset ℤ) (g : ℤ → ℤ[T;T⁻¹]), (∑ i ∈ s, g i).coeff m = ∑ i ∈ s, (g i).coeff m :=
      fun s g => by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons x s hx ih =>
          rw [Finset.sum_cons, Finset.sum_cons, ← ih]
          rfl
    rw [hcs]
    simp_rw [← single_eq_C_mul_T]
    by_cases hm : m ∈ p.coeff.support
    · rw [Finset.sum_eq_single m]
      · change p.coeff m = (Finsupp.single m (p.coeff m) : ℤ →₀ ℤ) m; simp
      · intro i _ hne; change (Finsupp.single i (p.coeff i) : ℤ →₀ ℤ) m = 0; simp [hne]
      · intro hc; exact (hc hm).elim
    · rw [Finsupp.notMem_support_iff.mp hm]
      symm; refine Finset.sum_eq_zero fun i hi => ?_
      change (Finsupp.single i (p.coeff i) : ℤ →₀ ℤ) m = 0
      simp [show i ≠ m from fun h => hm (h ▸ hi)]
  conv_lhs => rw [hp_eq, Finset.sum_mul]
  have hcs : ∀ (s : Finset ℤ) (g : ℤ → ℤ[T;T⁻¹]), (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k :=
    fun s g => by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons x s hx ih =>
        rw [Finset.sum_cons, Finset.sum_cons, ← ih]
        rfl
  rw [hcs]
  exact Finset.sum_congr rfl fun i _ => coeff_C_mul_T_mul i (p.coeff i) q k

private lemma coeff_mul_of_ge (p q : ℤ[T;T⁻¹]) {a b : ℤ}
    (hp : ∀ i : ℤ, i < a → p.coeff i = 0)
    (hq : ∀ j : ℤ, j < b → q.coeff j = 0) :
    (∀ k : ℤ, k < a + b → (p * q).coeff k = 0) ∧ (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  constructor
  · intro k hk
    rw [coeff_mul_sum_eq]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hia : a ≤ i := by
      by_contra hlt; exact (Finsupp.mem_support_iff.mp hi) (hp i (lt_of_not_ge hlt))
    rw [hq (k - i) (by omega), mul_zero]
  · rw [coeff_mul_sum_eq]
    by_cases ha : a ∈ p.coeff.support
    · rw [Finset.sum_eq_single a]
      · simp
      · intro i hi hne
        have hia : a ≤ i := by
          by_contra hlt; exact (Finsupp.mem_support_iff.mp hi) (hp i (lt_of_not_ge hlt))
        rw [hq (a + b - i) (by omega), mul_zero]
      · intro hc; exact (hc ha).elim
    · rw [Finsupp.notMem_support_iff.mp ha, zero_mul]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hia : a ≤ i := by
        by_contra hlt; exact (Finsupp.mem_support_iff.mp hi) (hp i (lt_of_not_ge hlt))
      have hne : i ≠ a := fun h => ha (h ▸ hi)
      rw [hq (a + b - i) (by omega), mul_zero]

private lemma signed_basis_iff
    {M I : Type} [AddCommGroup M] [Module ℤ[T;T⁻¹] M] [DecidableEq I]
    (β : M →+ M) (pair : M →+ M →+ ℤ[T;T⁻¹]) (τ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹])
    (C_b : Module.Basis I ℤ[T;T⁻¹] M)
    (hβ_semi : ∀ (p : ℤ[T;T⁻¹]) (x : M), β (p • x) = invert p • β x)
    (hpair_l : ∀ (p : ℤ[T;T⁻¹]) (x y : M), pair (p • x) y = p * pair x y)
    (hτ : (∀ p, τ p = p) ∨ (∀ p, τ p = invert p))
    (hpair_r : ∀ (p : ℤ[T;T⁻¹]) (x y : M), pair x (p • y) = τ p * pair x y)
    (hβC : ∀ a, β (C_b a) = C_b a)
    (hpairC : ∀ a b, InShift (if a = b then 1 else 0) (pair (C_b a) (C_b b)))
    (ξ : M) :
    (β ξ = ξ ∧ InShift 1 (pair ξ ξ)) ↔ ∃ a, ξ = C_b a ∨ ξ = -C_b a := by
  constructor
  · rintro ⟨hβξ, hξξ⟩
    let f : I →₀ ℤ[T;T⁻¹] := C_b.repr ξ
    have hξ_eq : ξ = f.sum fun a p => p • C_b a := (C_b.linearCombination_repr ξ).symm
    have hf_inv : ∀ a : I, invert (f a) = f a := by
      intro a
      have h1 : β ξ = f.sum fun b p => invert p • C_b b := by
        rw [hξ_eq, Finsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun b _ => by rw [hβ_semi, hβC]
      have h2 := congrArg (fun x => C_b.repr x a) (h1.symm.trans hβξ)
      have hl : C_b.repr (f.sum fun b p => invert p • C_b b) a = invert (f a) := by
        rw [Finsupp.sum, map_sum]
        simp only [Finsupp.finsetSum_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
          Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        by_cases ha : a ∈ f.support
        · rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hne; simp [hne]
          · intro hc; exact (hc ha).elim
        · rw [Finsupp.notMem_support_iff.mp ha, map_zero]
          refine Finset.sum_eq_zero fun b hb => by simp [show b ≠ a from fun h => ha (h ▸ hb)]
      rw [hl] at h2; exact h2
    have hpair_exp : pair ξ ξ = ∑ a ∈ f.support, ∑ b ∈ f.support, f a * f b * pair (C_b a) (C_b b) := by
      rw [hξ_eq, Finsupp.sum]
      simp_rw [map_sum, AddMonoidHom.finsetSum_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hpair_l, hpair_r]
      have hτf : τ (f b) = f b := by
        rcases hτ with hid | hinv
        · exact hid _
        · rw [hinv, hf_inv b]
      rw [hτf]; ring
    have hf_ne : f.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : pair ξ ξ = 0 := by rw [hpair_exp, hempty]; simp
      have h1 := inShift_coeff_zero hξξ
      rw [h0] at h1; change (0 : ℤ) = 1 at h1; norm_num at h1
    let exps : Finset ℤ := f.support.biUnion fun a => (f a).coeff.support
    have hexps_ne : exps.Nonempty := by
      obtain ⟨a, ha⟩ := hf_ne
      have hfa_ne : (f a).coeff ≠ 0 := fun h0 =>
        (Finsupp.mem_support_iff.mp ha) (LaurentPolynomial.ext fun k => by
          simpa using congrArg (fun q : ℤ →₀ ℤ => q k) h0)
      obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr hfa_ne
      exact ⟨k, Finset.mem_biUnion.mpr ⟨a, ha, hk⟩⟩
    let d : ℤ := exps.min' hexps_ne
    have hf_ge : ∀ a : I, ∀ k : ℤ, k < d → (f a).coeff k = 0 := by
      intro a k hk
      by_contra hne
      have ha : a ∈ f.support := Finsupp.mem_support_iff.mpr fun h0 => hne (by simp [h0])
      have hmem : k ∈ exps := Finset.mem_biUnion.mpr ⟨a, ha, Finsupp.mem_support_iff.mpr hne⟩
      have hle : d ≤ k := Finset.min'_le exps k hmem
      omega
    have hd_le_zero : d ≤ 0 := by
      obtain ⟨a, ha, hd_a⟩ := Finset.mem_biUnion.mp (Finset.min'_mem exps hexps_ne)
      have hneg_ne : (f a).coeff (-d) ≠ 0 := by
        rw [← invert_apply, hf_inv a]
        exact Finsupp.mem_support_iff.mp hd_a
      have hle : d ≤ -d := Finset.min'_le exps (-d)
        (Finset.mem_biUnion.mpr ⟨a, ha, Finsupp.mem_support_iff.mpr hneg_ne⟩)
      omega
    have hcoeff_sum : ∀ (s : Finset I) (g : I → ℤ[T;T⁻¹]) (k : ℤ),
        (∑ a ∈ s, g a).coeff k = ∑ a ∈ s, (g a).coeff k := fun s g k => by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        change (g a).coeff k + (∑ b ∈ s, g b).coeff k = _
        rw [ih]
    have hcoeff_2d : (pair ξ ξ).coeff (2 * d) = ∑ a ∈ f.support, (f a).coeff d * (f a).coeff d := by
      rw [hpair_exp, hcoeff_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hcoeff_sum, Finset.sum_eq_single a]
      · have h1 := coeff_mul_of_ge (f a) (f a) (hf_ge a) (hf_ge a)
        have h2 := coeff_mul_of_ge (f a * f a) (pair (C_b a) (C_b a))
          (by simpa [two_mul] using h1.1) (fun k hk => inShift_coeff_neg (hpairC a a) hk)
        have h2d := h2.2
        rw [add_zero, show d + d = 2 * d by ring] at h2d
        rw [h2d, show 2 * d = d + d by ring, h1.2, inShift_coeff_zero (hpairC a a)]
        simp
      · intro b _ hne
        have h1 := coeff_mul_of_ge (f a) (f b) (hf_ge a) (hf_ge b)
        have h2 := coeff_mul_of_ge (f a * f b) (pair (C_b a) (C_b b))
          (by simpa [two_mul] using h1.1) (fun k hk => inShift_coeff_neg (hpairC a b) hk)
        have h2d := h2.2
        rw [add_zero, show d + d = 2 * d by ring] at h2d
        rw [h2d, inShift_coeff_zero (hpairC a b), if_neg hne.symm, mul_zero]
      · intro hc; exact (hc ha).elim
    have hd_eq_zero : d = 0 := by
      by_contra hne
      have hlt : d < 0 := lt_of_le_of_ne hd_le_zero hne
      have hsum0 : ∑ a ∈ f.support, (f a).coeff d * (f a).coeff d = 0 := by
        rw [← hcoeff_2d]
        exact inShift_coeff_neg hξξ (by omega)
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_self_nonneg ((f a).coeff d)).mp hsum0
      obtain ⟨a, ha, hd_a⟩ := Finset.mem_biUnion.mp (Finset.min'_mem exps hexps_ne)
      have h0 : (f a).coeff d = 0 := mul_self_eq_zero.mp (hall0 a ha)
      exact (Finsupp.mem_support_iff.mp hd_a) h0
    have hf_const : ∀ a : I, f a = LaurentPolynomial.C ((f a).coeff 0) := by
      intro a; apply LaurentPolynomial.ext; intro k
      rw [LaurentPolynomial.C_apply]
      by_cases hk : k = 0
      · subst hk; simp
      · rw [if_neg hk]
        rcases lt_or_gt_of_ne hk with hlt | hgt
        · exact hf_ge a k (by omega)
        · rw [← hf_inv a, invert_apply]; exact hf_ge a (-k) (by omega)
    have hsum1 : ∑ a ∈ f.support, (f a).coeff 0 * (f a).coeff 0 = 1 := by
      have h0 := inShift_coeff_zero hξξ
      have := hcoeff_2d
      rw [hd_eq_zero, mul_zero] at this
      rw [← this, h0]
    have hex_nz : ∃ a₀ ∈ f.support, (f a₀).coeff 0 * (f a₀).coeff 0 = 1 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ a ∈ f.support, (f a).coeff 0 * (f a).coeff 0 = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have hle1 : (f a).coeff 0 * (f a).coeff 0 ≤ 1 := by
          have := Finset.single_le_sum (f := fun b => (f b).coeff 0 * (f b).coeff 0)
            (fun b _ => mul_self_nonneg _) ha
          omega
        have hnn : 0 ≤ (f a).coeff 0 * (f a).coeff 0 := mul_self_nonneg _
        have hne1 := hall a ha
        omega
      omega
    obtain ⟨a₀, ha₀, hsq1⟩ := hex_nz
    have hother : ∀ a ∈ f.support, a ≠ a₀ → f a = 0 := by
      intro a ha hne
      have hrest : ∑ b ∈ f.support.erase a₀, (f b).coeff 0 * (f b).coeff 0 = 0 := by
        have := Finset.add_sum_erase f.support (fun b => (f b).coeff 0 * (f b).coeff 0) ha₀
        omega
      have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => mul_self_nonneg _).mp hrest
        a (Finset.mem_erase.mpr ⟨hne, ha⟩)
      rw [hf_const a, mul_self_eq_zero.mp hsq0, map_zero]
    have hf_a0 : (f a₀).coeff 0 = 1 ∨ (f a₀).coeff 0 = -1 := sq_eq_one_iff.mp (by rwa [sq])
    have hξ_single : ξ = f a₀ • C_b a₀ := by
      rw [hξ_eq, Finsupp.sum, Finset.sum_eq_single a₀]
      · intro a ha hne; rw [hother a ha hne, zero_smul]
      · intro hc; exact (hc ha₀).elim
    refine ⟨a₀, ?_⟩
    rw [hξ_single, hf_const a₀]
    rcases hf_a0 with h1 | h1
    · left; rw [h1, map_one, one_smul]
    · right; rw [h1, map_neg, map_one, neg_one_smul]
  · rintro ⟨a, rfl | rfl⟩
    · refine ⟨hβC a, ?_⟩
      simpa using hpairC a a
    · refine ⟨by rw [map_neg, hβC], ?_⟩
      simpa using hpairC a a

theorem OMA.solution : type_of% @OMA.S_mo_478726.main := by
  intro M I _ _ _ β pair τ C_b hβ_semi hpair_l hτ hpair_r hβC hpairC
  refine ⟨fun ξ => signed_basis_iff β pair τ C_b hβ_semi hpair_l hτ hpair_r hβC hpairC ξ, ?_⟩
  intro J _ D hβD hpairD b
  exact (signed_basis_iff β pair τ C_b hβ_semi hpair_l hτ hpair_r hβC hpairC (D b)).mp
    ⟨hβD b, by simpa using hpairD b b⟩

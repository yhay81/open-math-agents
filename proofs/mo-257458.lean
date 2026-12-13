import OMAStatements.S_mo_257458

open LaurentPolynomial OMA.S_mo_257458

private lemma coeff_trunc (i j : ℤ) (p : ℤ[T;T⁻¹]) (k : ℤ) :
    (degTrunc i j p).coeff k = if i ≤ k ∧ k ≤ j then p.coeff k else 0 := by
  classical
  unfold degTrunc
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hterm : ∀ n : ℤ, (C (p.coeff n) * T n : ℤ[T;T⁻¹]).coeff k = if n = k then p.coeff n else 0 := by
    intro n
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_congr rfl fun n _ => hterm n]
  by_cases hkr : i ≤ k ∧ k ≤ j
  · rw [if_pos hkr]
    by_cases hks : k ∈ p.coeff.support
    · rw [Finset.sum_eq_single k]
      · simp
      · intro n _ hnk; simp [hnk]
      · intro h; exact False.elim (h (Finset.mem_filter.mpr ⟨hks, hkr⟩))
    · have hk0 : p.coeff k = 0 := Finsupp.notMem_support_iff.mp hks
      rw [hk0]
      refine Finset.sum_eq_zero fun n hn => ?_
      have hnk : n ≠ k := fun h => hks (h ▸ (Finset.mem_filter.mp hn).1)
      simp [hnk]
  · rw [if_neg hkr]
    refine Finset.sum_eq_zero fun n hn => ?_
    have hnk : n ≠ k := fun h => hkr (h ▸ (Finset.mem_filter.mp hn).2)
    simp [hnk]

private lemma coeff_mul_eq_sum (p q : ℤ[T;T⁻¹]) (k : ℤ) :
    (p * q).coeff k = ∑ x ∈ p.coeff.support ×ˢ q.coeff.support, if x.1 + x.2 = k then p.coeff x.1 * q.coeff x.2 else 0 := by
  classical
  rw [AddMonoidAlgebra.coeff_mul, Finset.sum_product]
  rfl

private lemma trunc_eq_self_of_inRange {i j : ℤ} {p : ℤ[T;T⁻¹]} (hp : InRange i j p) :
    degTrunc i j p = p := by
  apply LaurentPolynomial.ext
  intro k
  rw [coeff_trunc]
  by_cases hkr : i ≤ k ∧ k ≤ j
  · rw [if_pos hkr]
  · rw [if_neg hkr]
    by_contra hne
    exact hkr (hp k (Ne.symm hne))

private lemma inRange_T {i j n : ℤ} (h1 : i ≤ n) (h2 : n ≤ j) : InRange i j (T n) := by
  intro k hk
  rw [LaurentPolynomial.T_apply] at hk
  by_cases h : n = k
  · subst h; exact ⟨h1, h2⟩
  · rw [if_neg h] at hk; exact False.elim (hk rfl)

theorem OMA.solution : type_of% @OMA.S_mo_257458.main := by
  intro i j hij
  constructor
  · rintro ⟨hassoc, u, hu, hunit⟩
    by_cases hi0 : i = 0
    · left; exact ⟨hi0, hi0 ▸ hij⟩
    · by_cases hj0 : j = 0
      · right; exact ⟨hj0 ▸ hij, hj0⟩
      · exfalso
        by_cases hi_pos : 0 < i
        · have hTi : InRange i j (T i) := inRange_T le_rfl hij
          have heq := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff i) (hunit (T i) hTi)
          rw [truncMul, coeff_trunc, if_pos ⟨le_rfl, hij⟩, LaurentPolynomial.T_apply, if_pos rfl] at heq
          rw [coeff_mul_eq_sum] at heq
          have hzero : (∑ x ∈ u.coeff.support ×ˢ (T i : ℤ[T;T⁻¹]).coeff.support,
              if x.1 + x.2 = i then u.coeff x.1 * (T i : ℤ[T;T⁻¹]).coeff x.2 else 0) = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            rw [Finset.mem_product] at hx
            have hu1 : i ≤ x.1 := (hu x.1 (Finsupp.mem_support_iff.mp hx.1)).1
            have hT2 : i ≤ x.2 := (hTi x.2 (Finsupp.mem_support_iff.mp hx.2)).1
            have hne : x.1 + x.2 ≠ i := by omega
            simp [hne]
          rw [hzero] at heq
          exact zero_ne_one heq
        · by_cases hj_neg : j < 0
          · have hTj : InRange i j (T j) := inRange_T hij le_rfl
            have heq := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff j) (hunit (T j) hTj)
            rw [truncMul, coeff_trunc, if_pos ⟨hij, le_rfl⟩, LaurentPolynomial.T_apply, if_pos rfl] at heq
            rw [coeff_mul_eq_sum] at heq
            have hzero : (∑ x ∈ u.coeff.support ×ˢ (T j : ℤ[T;T⁻¹]).coeff.support,
                if x.1 + x.2 = j then u.coeff x.1 * (T j : ℤ[T;T⁻¹]).coeff x.2 else 0) = 0 := by
              refine Finset.sum_eq_zero fun x hx => ?_
              rw [Finset.mem_product] at hx
              have hu1 : x.1 ≤ j := (hu x.1 (Finsupp.mem_support_iff.mp hx.1)).2
              have hT2 : x.2 ≤ j := (hTj x.2 (Finsupp.mem_support_iff.mp hx.2)).2
              have hne : x.1 + x.2 ≠ j := by omega
              simp [hne]
            rw [hzero] at heq
            exact zero_ne_one heq
          · have hi_neg : i < 0 := by omega
            have hj_pos : 0 < j := by omega
            have hTm1 : InRange i j (T (-1)) := inRange_T (by omega) (by omega)
            have hT1 : InRange i j (T 1) := inRange_T (by omega) (by omega)
            have hTj : InRange i j (T j) := inRange_T hij le_rfl
            have h := hassoc (T (-1)) (T 1) (T j) hTm1 hT1 hTj
            have hlhs : truncMul i j (truncMul i j (T (-1)) (T 1)) (T j) = T j := by
              have h1 : truncMul i j (T (-1)) (T 1) = T 0 := by
                rw [truncMul, ← LaurentPolynomial.T_add]
                norm_num
                exact trunc_eq_self_of_inRange (inRange_T (by omega) (by omega))
              rw [h1, truncMul, ← LaurentPolynomial.T_add, zero_add]
              exact trunc_eq_self_of_inRange hTj
            have hrhs : truncMul i j (T (-1)) (truncMul i j (T 1) (T j)) = 0 := by
              have h1 : truncMul i j (T 1) (T j) = 0 := by
                rw [truncMul, ← LaurentPolynomial.T_add]
                apply LaurentPolynomial.ext
                intro k
                rw [coeff_trunc, LaurentPolynomial.T_apply]
                change (if i ≤ k ∧ k ≤ j then if 1 + j = k then 1 else 0 else 0) = 0
                split_ifs with h1 h2
                · omega
                · rfl
                · rfl
              rw [h1, truncMul, mul_zero]
              apply LaurentPolynomial.ext
              intro k
              rw [coeff_trunc]
              simp
            rw [hlhs, hrhs] at h
            have hc := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff j) h
            rw [LaurentPolynomial.T_apply, if_pos rfl] at hc
            exact one_ne_zero hc
  · rintro (⟨rfl, hj⟩ | ⟨hi, rfl⟩)
    · refine ⟨?_, T 0, inRange_T le_rfl hj, fun a ha => ?_⟩
      · intro a b c ha hb hc
        apply LaurentPolynomial.ext
        intro k
        simp only [truncMul]
        rw [coeff_trunc, coeff_trunc]
        by_cases hk : 0 ≤ k ∧ k ≤ j
        · rw [if_pos hk, if_pos hk]
          have hL : (degTrunc 0 j (a * b) * c).coeff k = (a * b * c).coeff k := by
            rw [coeff_mul_eq_sum, coeff_mul_eq_sum]
            have h1 : ∀ x : ℤ × ℤ, x.1 + x.2 = k → (c.coeff x.2 ≠ 0) →
                (degTrunc 0 j (a * b)).coeff x.1 = (a * b).coeff x.1 := by
              intro x hx hcx
              have hx2 : 0 ≤ x.2 := (hc x.2 hcx).1
              rw [coeff_trunc]
              by_cases hx1 : 0 ≤ x.1
              · rw [if_pos ⟨hx1, by omega⟩]
              · rw [if_neg (by omega)]
                symm
                rw [coeff_mul_eq_sum]
                refine Finset.sum_eq_zero fun y hy => ?_
                rw [Finset.mem_product] at hy
                have ha1 : 0 ≤ y.1 := (ha y.1 (Finsupp.mem_support_iff.mp hy.1)).1
                have hb2 : 0 ≤ y.2 := (hb y.2 (Finsupp.mem_support_iff.mp hy.2)).1
                have hne : y.1 + y.2 ≠ x.1 := by omega
                simp [hne]
            let S := ((degTrunc 0 j (a * b)).coeff.support ∪ (a * b).coeff.support) ×ˢ c.coeff.support
            have hsub1 : (degTrunc 0 j (a * b)).coeff.support ×ˢ c.coeff.support ⊆ S :=
              Finset.product_subset_product Finset.subset_union_left (Finset.Subset.refl _)
            have hsub2 : (a * b).coeff.support ×ˢ c.coeff.support ⊆ S :=
              Finset.product_subset_product Finset.subset_union_right (Finset.Subset.refl _)
            rw [Finset.sum_subset hsub1, Finset.sum_subset hsub2]
            · refine Finset.sum_congr rfl fun x hx => ?_
              split_ifs with hxk
              · rw [h1 x hxk (Finsupp.mem_support_iff.mp (Finset.mem_product.mp hx).2)]
              · rfl
            · intro x hx hnot
              rw [Finset.mem_product] at hx hnot
              have h0 : (a * b).coeff x.1 = 0 := by
                by_contra hne
                exact hnot ⟨Finsupp.mem_support_iff.mpr hne, hx.2⟩
              simp [h0]
            · intro x hx hnot
              rw [Finset.mem_product] at hx hnot
              have h0 : (degTrunc 0 j (a * b)).coeff x.1 = 0 := by
                by_contra hne
                exact hnot ⟨Finsupp.mem_support_iff.mpr hne, hx.2⟩
              simp [h0]
          have hR : (a * degTrunc 0 j (b * c)).coeff k = (a * (b * c)).coeff k := by
            rw [coeff_mul_eq_sum, coeff_mul_eq_sum]
            have h1 : ∀ x : ℤ × ℤ, x.1 + x.2 = k → (a.coeff x.1 ≠ 0) →
                (degTrunc 0 j (b * c)).coeff x.2 = (b * c).coeff x.2 := by
              intro x hx hax
              have hx1 : 0 ≤ x.1 := (ha x.1 hax).1
              rw [coeff_trunc]
              by_cases hx2 : 0 ≤ x.2
              · rw [if_pos ⟨hx2, by omega⟩]
              · rw [if_neg (by omega)]
                symm
                rw [coeff_mul_eq_sum]
                refine Finset.sum_eq_zero fun y hy => ?_
                rw [Finset.mem_product] at hy
                have hb1 : 0 ≤ y.1 := (hb y.1 (Finsupp.mem_support_iff.mp hy.1)).1
                have hc2 : 0 ≤ y.2 := (hc y.2 (Finsupp.mem_support_iff.mp hy.2)).1
                have hne : y.1 + y.2 ≠ x.2 := by omega
                simp [hne]
            let S := a.coeff.support ×ˢ ((degTrunc 0 j (b * c)).coeff.support ∪ (b * c).coeff.support)
            have hsub1 : a.coeff.support ×ˢ (degTrunc 0 j (b * c)).coeff.support ⊆ S :=
              Finset.product_subset_product (Finset.Subset.refl _) Finset.subset_union_left
            have hsub2 : a.coeff.support ×ˢ (b * c).coeff.support ⊆ S :=
              Finset.product_subset_product (Finset.Subset.refl _) Finset.subset_union_right
            rw [Finset.sum_subset hsub1, Finset.sum_subset hsub2]
            · refine Finset.sum_congr rfl fun x hx => ?_
              split_ifs with hxk
              · rw [h1 x hxk (Finsupp.mem_support_iff.mp (Finset.mem_product.mp hx).1)]
              · rfl
            · intro x hx hnot
              rw [Finset.mem_product] at hx hnot
              have h0 : (b * c).coeff x.2 = 0 := by
                by_contra hne
                exact hnot ⟨hx.1, Finsupp.mem_support_iff.mpr hne⟩
              simp [h0]
            · intro x hx hnot
              rw [Finset.mem_product] at hx hnot
              have h0 : (degTrunc 0 j (b * c)).coeff x.2 = 0 := by
                by_contra hne
                exact hnot ⟨hx.1, Finsupp.mem_support_iff.mpr hne⟩
              simp [h0]
          rw [hL, hR, mul_assoc]
        · rw [if_neg hk, if_neg hk]
      · rw [truncMul, LaurentPolynomial.T_zero, one_mul]
        exact trunc_eq_self_of_inRange ha
    · refine ⟨?_, T 0, inRange_T hi le_rfl, fun a ha => ?_⟩
      · intro a b c ha hb hc
        apply LaurentPolynomial.ext
        intro k
        simp only [truncMul]
        rw [coeff_trunc, coeff_trunc]
        by_cases hk : i ≤ k ∧ k ≤ 0
        · rw [if_pos hk, if_pos hk]
          have hL : (degTrunc i 0 (a * b) * c).coeff k = (a * b * c).coeff k := by
            rw [coeff_mul_eq_sum, coeff_mul_eq_sum]
            have h1 : ∀ x : ℤ × ℤ, x.1 + x.2 = k → (c.coeff x.2 ≠ 0) →
                (degTrunc i 0 (a * b)).coeff x.1 = (a * b).coeff x.1 := by
              intro x hx hcx
              have hx2 : x.2 ≤ 0 := (hc x.2 hcx).2
              rw [coeff_trunc]
              by_cases hx1 : x.1 ≤ 0
              · rw [if_pos ⟨by omega, hx1⟩]
              · rw [if_neg (by omega)]
                symm
                rw [coeff_mul_eq_sum]
                refine Finset.sum_eq_zero fun y hy => ?_
                rw [Finset.mem_product] at hy
                have ha1 : y.1 ≤ 0 := (ha y.1 (Finsupp.mem_support_iff.mp hy.1)).2
                have hb2 : y.2 ≤ 0 := (hb y.2 (Finsupp.mem_support_iff.mp hy.2)).2
                have hne : y.1 + y.2 ≠ x.1 := by omega
                simp [hne]
            let S := ((degTrunc i 0 (a * b)).coeff.support ∪ (a * b).coeff.support) ×ˢ c.coeff.support
            have hsub1 : (degTrunc i 0 (a * b)).coeff.support ×ˢ c.coeff.support ⊆ S :=
              Finset.product_subset_product Finset.subset_union_left (Finset.Subset.refl _)
            have hsub2 : (a * b).coeff.support ×ˢ c.coeff.support ⊆ S :=
              Finset.product_subset_product Finset.subset_union_right (Finset.Subset.refl _)
            rw [Finset.sum_subset hsub1, Finset.sum_subset hsub2]
            · refine Finset.sum_congr rfl fun x hx => ?_
              split_ifs with hxk
              · rw [h1 x hxk (Finsupp.mem_support_iff.mp (Finset.mem_product.mp hx).2)]
              · rfl
            · intro x hx hnot
              rw [Finset.mem_product] at hx hnot
              have h0 : (a * b).coeff x.1 = 0 := by
                by_contra hne
                exact hnot ⟨Finsupp.mem_support_iff.mpr hne, hx.2⟩
              simp [h0]
            · intro x hx hnot
              rw [Finset.mem_product] at hx hnot
              have h0 : (degTrunc i 0 (a * b)).coeff x.1 = 0 := by
                by_contra hne
                exact hnot ⟨Finsupp.mem_support_iff.mpr hne, hx.2⟩
              simp [h0]
          have hR : (a * degTrunc i 0 (b * c)).coeff k = (a * (b * c)).coeff k := by
            rw [coeff_mul_eq_sum, coeff_mul_eq_sum]
            have h1 : ∀ x : ℤ × ℤ, x.1 + x.2 = k → (a.coeff x.1 ≠ 0) →
                (degTrunc i 0 (b * c)).coeff x.2 = (b * c).coeff x.2 := by
              intro x hx hax
              have hx1 : x.1 ≤ 0 := (ha x.1 hax).2
              rw [coeff_trunc]
              by_cases hx2 : x.2 ≤ 0
              · rw [if_pos ⟨by omega, hx2⟩]
              · rw [if_neg (by omega)]
                symm
                rw [coeff_mul_eq_sum]
                refine Finset.sum_eq_zero fun y hy => ?_
                rw [Finset.mem_product] at hy
                have hb1 : y.1 ≤ 0 := (hb y.1 (Finsupp.mem_support_iff.mp hy.1)).2
                have hc2 : y.2 ≤ 0 := (hc y.2 (Finsupp.mem_support_iff.mp hy.2)).2
                have hne : y.1 + y.2 ≠ x.2 := by omega
                simp [hne]
            let S := a.coeff.support ×ˢ ((degTrunc i 0 (b * c)).coeff.support ∪ (b * c).coeff.support)
            have hsub1 : a.coeff.support ×ˢ (degTrunc i 0 (b * c)).coeff.support ⊆ S :=
              Finset.product_subset_product (Finset.Subset.refl _) Finset.subset_union_left
            have hsub2 : a.coeff.support ×ˢ (b * c).coeff.support ⊆ S :=
              Finset.product_subset_product (Finset.Subset.refl _) Finset.subset_union_right
            rw [Finset.sum_subset hsub1, Finset.sum_subset hsub2]
            · refine Finset.sum_congr rfl fun x hx => ?_
              split_ifs with hxk
              · rw [h1 x hxk (Finsupp.mem_support_iff.mp (Finset.mem_product.mp hx).1)]
              · rfl
            · intro x hx hnot
              rw [Finset.mem_product] at hx hnot
              have h0 : (b * c).coeff x.2 = 0 := by
                by_contra hne
                exact hnot ⟨hx.1, Finsupp.mem_support_iff.mpr hne⟩
              simp [h0]
            · intro x hx hnot
              rw [Finset.mem_product] at hx hnot
              have h0 : (degTrunc i 0 (b * c)).coeff x.2 = 0 := by
                by_contra hne
                exact hnot ⟨hx.1, Finsupp.mem_support_iff.mpr hne⟩
              simp [h0]
          rw [hL, hR, mul_assoc]
        · rw [if_neg hk, if_neg hk]
      · rw [truncMul, LaurentPolynomial.T_zero, one_mul]
        exact trunc_eq_self_of_inRange ha

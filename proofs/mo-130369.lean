import OMAStatements.S_mo_130369
import Mathlib

open OMA.S_mo_130369

section Helpers

universe u

private lemma part1 {H G : Type u} [CommRing H] [Algebra ℚ H] [CommRing G] [Algebra ℚ G]
    (d : ℕ) (hd : 1 ≤ d)
    (Hgr : ℕ → Submodule ℚ H) (Ggr : ℕ → Submodule ℚ G)
    (iStar : H →ₐ[ℚ] G) (ω : H) (intT : H →ₗ[ℚ] ℚ) (intX : G →ₗ[ℚ] ℚ)
    (hH_ex : ∀ x : H, ∃ f : ℕ →₀ H, (∀ j, f j ∈ Hgr j) ∧ x = f.sum fun _ y => y)
    (hH_un : ∀ f : ℕ →₀ H, (∀ j, f j ∈ Hgr j) → (f.sum fun _ y => y) = 0 → ∀ j, f j = 0)
    (hG_ex : ∀ x : G, ∃ g : ℕ →₀ G, (∀ j, g j ∈ Ggr j) ∧ x = g.sum fun _ y => y)
    (hG_un : ∀ g : ℕ →₀ G, (∀ j, g j ∈ Ggr j) → (g.sum fun _ y => y) = 0 → ∀ j, g j = 0)
    (hH_top : ∀ j, d < j → Hgr j = ⊥)
    (hG_top : ∀ j, d - 1 < j → Ggr j = ⊥)
    (hω : ω ∈ Hgr 1)
    (hmulω : ∀ j x, x ∈ Hgr j → x * ω ∈ Hgr (j + 1))
    (hi_gr : ∀ j x, x ∈ Hgr j → iStar x ∈ Ggr j)
    (hproj : ∀ x : H, intX (iStar x) = intT (x * ω))
    (hPD_T : ∀ j, j ≤ d → ∀ x ∈ Hgr j, (∀ y ∈ Hgr (d - j), intT (x * y) = 0) → x = 0)
    (hPD_X : ∀ j, j ≤ d - 1 → ∀ z ∈ Ggr j, (∀ w ∈ Ggr (d - 1 - j), intX (z * w) = 0) → z = 0)
    (hHL : ∀ j, 2 * j < d - 1 → ∀ x ∈ Hgr j, x * ω = 0 → x = 0)
    (hLHT : ∀ j, 2 * j ≤ d - 1 → ∀ w ∈ Ggr j, ∃ y ∈ Hgr j, iStar y = w) :
    (∀ x : H, iStar x = 0 ↔ x * ω = 0) ∧ Nonempty ((H ⧸ mulKer ω) ≃ₐ[ℚ] iStar.range) := by
  have _ := hd
  have _ := hω
  have _ := hG_ex
  have hhom : ∀ j, ∀ x ∈ Hgr j, iStar x = 0 ↔ x * ω = 0 := by
    intro j x hx
    by_cases hjd : d ≤ j
    · have hix : iStar x = 0 := by
        have hmem := hi_gr j x hx
        rw [hG_top j (by omega)] at hmem
        simpa using hmem
      have hxω : x * ω = 0 := by
        have hmem := hmulω j x hx
        rw [hH_top (j + 1) (by omega)] at hmem
        simpa using hmem
      exact ⟨fun _ => hxω, fun _ => hix⟩
    · have hjle : j ≤ d - 1 := by omega
      constructor
      · intro hix
        refine hPD_T (j + 1) (by omega) (x * ω) (hmulω j x hx) ?_
        intro y hy
        calc intT (x * ω * y) = intT (x * y * ω) := by ring_nf
          _ = intX (iStar (x * y)) := (hproj (x * y)).symm
          _ = intX (iStar x * iStar y) := by rw [map_mul]
          _ = 0 := by rw [hix, zero_mul, map_zero]
      · intro hxω
        by_cases hsmall : 2 * j < d - 1
        · rw [hHL j hsmall x hx hxω, map_zero]
        · refine hPD_X j hjle (iStar x) (hi_gr j x hx) ?_
          intro w hw
          have hdual : 2 * (d - 1 - j) ≤ d - 1 := by omega
          rcases hLHT (d - 1 - j) hdual w hw with ⟨y, _, rfl⟩
          calc intX (iStar x * iStar y) = intX (iStar (x * y)) := by rw [← map_mul]
            _ = intT (x * y * ω) := hproj (x * y)
            _ = intT (x * ω * y) := by ring_nf
            _ = 0 := by rw [hxω, zero_mul, map_zero]
  have hker : ∀ x : H, iStar x = 0 ↔ x * ω = 0 := by
    intro x
    rcases hH_ex x with ⟨f, hf, rfl⟩
    have hsum_i : iStar (f.sum fun _ y => y) = (f.mapRange iStar (map_zero iStar)).sum fun _ y => y := by
      simp only [Finsupp.sum, map_sum]
      symm
      refine Finset.sum_subset Finsupp.support_mapRange ?_
      intro j _ hnot
      have h0 : (f.mapRange iStar (map_zero iStar)) j = 0 := by
        simpa [Finsupp.mem_support_iff] using hnot
      simpa [Finsupp.mapRange_apply] using h0
    have hsum_ω : (f.sum fun _ y => y) * ω =
        (f.sum fun j y => Finsupp.single (j + 1) (y * ω)).sum fun _ z => z := by
      simp only [Finsupp.sum, Finset.sum_mul]
      classical
      have hfin : (∑ j ∈ f.support, f j * ω) =
          (∑ j ∈ f.support, Finsupp.single (j + 1) (f j * ω)).sum fun _ z => z := by
        let g : ℕ →₀ H := ∑ j ∈ f.support, Finsupp.single (j + 1) (f j * ω)
        have hsupp : g.support ⊆ f.support.image (· + 1) := by
          intro k hk
          rw [Finsupp.mem_support_iff] at hk
          change (∑ j ∈ f.support, Finsupp.single (j + 1) (f j * ω)) k ≠ 0 at hk
          rw [Finsupp.finsetSum_apply] at hk
          obtain ⟨j, hj, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
          have heq : j + 1 = k := by
            by_contra hne
            exact hjne (Finsupp.single_eq_of_ne (Ne.symm hne))
          exact Finset.mem_image.mpr ⟨j, hj, heq⟩
        calc ∑ j ∈ f.support, f j * ω
            = ∑ k ∈ f.support.image (· + 1), g k := by
              rw [Finset.sum_image (fun a _ b _ h => Nat.succ.inj h)]
              refine Finset.sum_congr rfl fun j hj => ?_
              change f j * ω = (∑ j' ∈ f.support, Finsupp.single (j' + 1) (f j' * ω)) (j + 1)
              rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
              · simp
              · intro j' _ hne
                exact Finsupp.single_eq_of_ne (by omega)
              · intro hnot; exact absurd hj hnot
          _ = ∑ k ∈ g.support, g k := by
              symm
              refine Finset.sum_subset hsupp fun k _ hk => ?_
              simpa [Finsupp.mem_support_iff] using hk
      exact hfin
    let g1 : ℕ →₀ G := f.mapRange iStar (map_zero iStar)
    let g2 : ℕ →₀ H := f.sum fun j y => Finsupp.single (j + 1) (y * ω)
    have hg1 : ∀ j, g1 j ∈ Ggr j := fun j => by
      simpa [g1, Finsupp.mapRange_apply] using hi_gr j (f j) (hf j)
    have hg2 : ∀ k, g2 k ∈ Hgr k := by
      intro k
      change (∑ j ∈ f.support, Finsupp.single (j + 1) (f j * ω)) k ∈ Hgr k
      rw [Finsupp.finsetSum_apply]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hjk : j + 1 = k
      · subst hjk; simpa using hmulω j (f j) (hf j)
      · rw [Finsupp.single_eq_of_ne (Ne.symm hjk)]; exact (Hgr k).zero_mem
    have hg2_apply : ∀ j, g2 (j + 1) = f j * ω := by
      intro j
      change (∑ j' ∈ f.support, Finsupp.single (j' + 1) (f j' * ω)) (j + 1) = f j * ω
      rw [Finsupp.finsetSum_apply]
      by_cases hj : j ∈ f.support
      · rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hne; exact Finsupp.single_eq_of_ne (by omega)
        · intro hnot; exact absurd hj hnot
      · have hf0 : f j = 0 := by simpa [Finsupp.mem_support_iff] using hj
        rw [hf0, zero_mul]
        refine Finset.sum_eq_zero fun j' hj' => ?_
        have hne : j' + 1 ≠ j + 1 := by
          intro heq
          have : j' = j := Nat.succ.inj heq
          exact hj (this ▸ hj')
        exact Finsupp.single_eq_of_ne hne.symm
    have hg2_zero : g2 0 = 0 := by
      change (∑ j' ∈ f.support, Finsupp.single (j' + 1) (f j' * ω)) 0 = 0
      rw [Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun j' _ => Finsupp.single_eq_of_ne (Nat.succ_ne_zero j').symm
    constructor
    · intro hi
      rw [hsum_i] at hi
      have hall := hG_un g1 hg1 hi
      rw [hsum_ω]
      have hg2_eq : g2 = 0 := by
        ext k
        cases k with
        | zero => exact hg2_zero
        | succ j =>
          rw [hg2_apply j, Finsupp.zero_apply]
          have h0 : iStar (f j) = 0 := by simpa [g1, Finsupp.mapRange_apply] using hall j
          exact (hhom j (f j) (hf j)).mp h0
      rw [show (f.sum fun j y => Finsupp.single (j + 1) (y * ω)) = g2 from rfl, hg2_eq, Finsupp.sum_zero_index]
    · intro hm
      rw [hsum_ω] at hm
      have hall := hH_un g2 hg2 hm
      rw [hsum_i]
      have hg1_eq : g1 = 0 := by
        ext j
        change iStar (f j) = 0
        have h0 : f j * ω = 0 := by rw [← hg2_apply j]; exact hall (j + 1)
        exact (hhom j (f j) (hf j)).mpr h0
      rw [show (f.mapRange iStar (map_zero iStar)) = g1 from rfl, hg1_eq, Finsupp.sum_zero_index]
  let φ : (H ⧸ mulKer ω) →ₐ[ℚ] iStar.range :=
    Ideal.Quotient.liftₐ (mulKer ω) iStar.rangeRestrict (fun x hx => by
      have h0 : x * ω = 0 := hx
      exact Subtype.ext ((hker x).mpr h0))
  refine ⟨hker, ⟨AlgEquiv.ofBijective φ ⟨?_, ?_⟩⟩⟩
  · intro a b hab
    induction a using Quotient.inductionOn' with
    | h x =>
      induction b using Quotient.inductionOn' with
      | h y =>
        change Ideal.Quotient.mk (mulKer ω) x = Ideal.Quotient.mk (mulKer ω) y
        rw [Ideal.Quotient.eq]
        change (x - y) * ω = 0
        have hi : iStar x = iStar y := congr_arg Subtype.val hab
        exact (hker (x - y)).mp (by rw [map_sub, hi, sub_self])
  · rintro ⟨_, x, rfl⟩
    exact ⟨Ideal.Quotient.mk (mulKer ω) x, rfl⟩

private def boxMem (n m : ℕ) (e : Fin 2 →₀ ℕ) : Prop := e 0 ≤ n ∧ e 1 ≤ m

private instance (n m : ℕ) : DecidablePred (boxMem n m) := fun e => by
  unfold boxMem; infer_instance

private lemma exp_eq_single_add (e : Fin 2 →₀ ℕ) :
    e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by
  ext i; fin_cases i <;> simp

private lemma ideal_coeff_zero (n m : ℕ) (p : MvPolynomial (Fin 2) ℚ)
    (hp : p ∈ prodProjIdeal n m) (e : Fin 2 →₀ ℕ) (he : boxMem n m e) :
    MvPolynomial.coeff e p = 0 := by
  rcases Ideal.mem_span_pair.mp hp with ⟨q0, q1, hq⟩
  rw [← hq, MvPolynomial.coeff_add, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  have hkill : ∀ (q : MvPolynomial (Fin 2) ℚ) (i : Fin 2) (k : ℕ), e i < k →
      ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal e,
        MvPolynomial.coeff uv.1 q * MvPolynomial.coeff uv.2 (MvPolynomial.X i ^ k) = 0 := by
    intro q i k hik
    refine Finset.sum_eq_zero fun uv huv => ?_
    have hsum : uv.1 i + uv.2 i = e i := by
      have := congr_arg (fun f : Fin 2 →₀ ℕ => f i) (Finset.HasAntidiagonal.mem_antidiagonal.mp huv)
      simpa [Finsupp.add_apply] using this
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    have hne : Finsupp.single i k ≠ uv.2 := by
      intro heq
      have := congr_arg (fun f : Fin 2 →₀ ℕ => f i) heq
      simp [Finsupp.single_eq_same] at this
      omega
    simp [hne]
  rw [hkill q0 0 (n + 1) (Nat.lt_succ_of_le he.1),
      hkill q1 1 (m + 1) (Nat.lt_succ_of_le he.2), add_zero]

private noncomputable def coeffLin (e : Fin 2 →₀ ℕ) : MvPolynomial (Fin 2) ℚ →ₗ[ℚ] ℚ where
  toFun := MvPolynomial.coeff e
  map_add' p q := MvPolynomial.coeff_add e p q
  map_smul' c p := by simp [MvPolynomial.coeff_smul]

private noncomputable def toCoeff (n m : ℕ) (e : Fin 2 →₀ ℕ) (he : boxMem n m e) :
    ProdProjRing n m →ₗ[ℚ] ℚ :=
  Submodule.liftQ ((prodProjIdeal n m).restrictScalars ℚ) (coeffLin e) (fun p hp =>
    ideal_coeff_zero n m p hp e he)

private lemma monomial_eq_X_pow (e : Fin 2 →₀ ℕ) (c : ℚ) :
    MvPolynomial.monomial e c =
      c • (MvPolynomial.X (0 : Fin 2) ^ e 0 * MvPolynomial.X (1 : Fin 2) ^ e 1) := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul, one_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
      ← exp_eq_single_add e]

private lemma monomial_mem_ideal_of_not_box (n m : ℕ) (e : Fin 2 →₀ ℕ) (he : ¬ boxMem n m e)
    (c : ℚ) : MvPolynomial.monomial e c ∈ prodProjIdeal n m := by
  rw [monomial_eq_X_pow, MvPolynomial.smul_eq_C_mul]
  unfold boxMem at he
  push Not at he
  by_cases h0 : n < e 0
  · have hsub : e 0 = (e 0 - (n + 1)) + (n + 1) := by omega
    have heq : MvPolynomial.C c * (MvPolynomial.X (0 : Fin 2) ^ e 0 * MvPolynomial.X 1 ^ e 1) =
        (MvPolynomial.C c * MvPolynomial.X 0 ^ (e 0 - (n + 1)) * MvPolynomial.X 1 ^ e 1) *
        MvPolynomial.X 0 ^ (n + 1) := by
      conv_lhs => rw [hsub, pow_add]
      ring
    rw [heq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
  · have h1 : m < e 1 := he (Nat.le_of_not_lt h0)
    have hsub : e 1 = (e 1 - (m + 1)) + (m + 1) := by omega
    have heq : MvPolynomial.C c * (MvPolynomial.X (0 : Fin 2) ^ e 0 * MvPolynomial.X 1 ^ e 1) =
        (MvPolynomial.C c * MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ (e 1 - (m + 1))) *
        MvPolynomial.X 1 ^ (m + 1) := by
      conv_lhs => rw [hsub, pow_add]
      ring
    rw [heq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

private lemma mk_eq_sum_box (n m : ℕ) (p : MvPolynomial (Fin 2) ℚ) :
    Ideal.Quotient.mk (prodProjIdeal n m) p =
      ∑ e ∈ p.support.filter (boxMem n m),
        MvPolynomial.coeff e p • (prodProjH1 n m ^ e 0 * prodProjH2 n m ^ e 1) := by
  have hp : p = ∑ e ∈ p.support, MvPolynomial.monomial e (MvPolynomial.coeff e p) :=
    p.as_sum
  conv_lhs => rw [hp]
  rw [map_sum]
  rw [← Finset.sum_filter_add_sum_filter_not p.support (boxMem n m)]
  have hdrop : ∑ e ∈ p.support.filter (fun e => ¬ boxMem n m e),
      Ideal.Quotient.mk (prodProjIdeal n m) (MvPolynomial.monomial e (MvPolynomial.coeff e p)) = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr
      (monomial_mem_ideal_of_not_box n m e (Finset.mem_filter.mp he).2 _)
  rw [hdrop, add_zero]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [monomial_eq_X_pow, MvPolynomial.smul_eq_C_mul, map_mul, map_mul, map_pow, map_pow]
  change algebraMap ℚ (ProdProjRing n m) (MvPolynomial.coeff e p) * _ = _
  rw [← Algebra.smul_def]
  rfl

private lemma toCoeff_congr {n m : ℕ} {e1 e2 : Fin 2 →₀ ℕ} {h1 : boxMem n m e1} {h2 : boxMem n m e2}
    (he : e1 = e2) : toCoeff n m e1 h1 = toCoeff n m e2 h2 := by
  subst he; rfl

private lemma toCoeff_h_pow (n m a b : ℕ) (e : Fin 2 →₀ ℕ) (he : boxMem n m e) :
    toCoeff n m e he (prodProjH1 n m ^ a * prodProjH2 n m ^ b) =
      if Finsupp.single 0 a + Finsupp.single 1 b = e then 1 else 0 := by
  change MvPolynomial.coeff e (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) = _
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial]

private lemma eq_zero_of_toCoeff (n m : ℕ) (x : ProdProjRing n m)
    (hx : ∀ e (he : boxMem n m e), toCoeff n m e he x = 0) : x = 0 := by
  induction x using Quotient.inductionOn' with
  | h p =>
    change Ideal.Quotient.mk (prodProjIdeal n m) p = 0
    rw [mk_eq_sum_box n m p]
    refine Finset.sum_eq_zero fun e he => ?_
    have hb : boxMem n m e := (Finset.mem_filter.mp he).2
    have hc : MvPolynomial.coeff e p = 0 := hx e hb
    rw [hc, zero_smul]

private lemma toCoeff_eq_zero_of_mem_gr (n m j : ℕ) (x : ProdProjRing n m)
    (hx : x ∈ prodProjGr n m j) (e : Fin 2 →₀ ℕ) (he : boxMem n m e) (hdeg : e 0 + e 1 ≠ j) :
    toCoeff n m e he x = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨a, b, hab, rfl⟩
    rw [toCoeff_h_pow n m a b e he]
    have hne : Finsupp.single 0 a + Finsupp.single 1 b ≠ e := by
      intro heq
      have h0 : a = e 0 := by
        have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) heq; simpa using this
      have h1 : b = e 1 := by
        have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) heq; simpa using this
      omega
    simp [hne]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | smul c y _ hy => rw [map_smul, hy, smul_zero]

private lemma box_exp_eq (a b : ℕ) (e : Fin 2 →₀ ℕ) :
    Finsupp.single 0 a + Finsupp.single 1 b = e ↔ a = e 0 ∧ b = e 1 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) h; simpa using this
    · have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) h; simpa using this
  · rintro ⟨rfl, rfl⟩
    exact (exp_eq_single_add e).symm

private noncomputable def coeffAt (n m j : ℕ) (x : ProdProjRing n m) (a : ℕ) : ℚ :=
  if h : a ≤ n ∧ a ≤ j ∧ j - a ≤ m then
    toCoeff n m (Finsupp.single 0 a + Finsupp.single 1 (j - a))
      (by simp [boxMem]; exact ⟨h.1, by omega⟩) x
  else 0

private lemma mem_gr_repr (n m j : ℕ) (x : ProdProjRing n m) (hx : x ∈ prodProjGr n m j) :
    x = ∑ a ∈ (Finset.range (n + 1)).filter (fun a => a ≤ j ∧ j - a ≤ m),
      coeffAt n m j x a • (prodProjH1 n m ^ a * prodProjH2 n m ^ (j - a)) := by
  let S := (Finset.range (n + 1)).filter (fun a => a ≤ j ∧ j - a ≤ m)
  set y : ProdProjRing n m :=
    ∑ a ∈ S, coeffAt n m j x a • (prodProjH1 n m ^ a * prodProjH2 n m ^ (j - a))
  have hy_mem : y ∈ prodProjGr n m j :=
    Submodule.sum_mem _ fun a ha =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, j - a, by
        have := (Finset.mem_filter.mp ha).2; omega, rfl⟩)
  suffices h0 : x - y = 0 from sub_eq_zero.mp h0
  apply eq_zero_of_toCoeff n m (x - y)
  intro e he
  rw [map_sub]
  by_cases hdeg : e 0 + e 1 = j
  · have ha_mem : e 0 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le he.1), ?_, ?_⟩
      · omega
      · have hje : j - e 0 = e 1 := by omega
        rw [hje]; exact he.2
    have hcond : e 0 ≤ n ∧ e 0 ≤ j ∧ j - e 0 ≤ m := ⟨he.1, by omega, by
      have hje : j - e 0 = e 1 := by omega
      rw [hje]; exact he.2⟩
    have hy_val : toCoeff n m e he y = toCoeff n m e he x := by
      simp only [y, map_sum, map_smul, smul_eq_mul]
      rw [Finset.sum_eq_single (e 0)]
      · rw [toCoeff_h_pow n m (e 0) (j - e 0) e he]
        have heq : Finsupp.single 0 (e 0) + Finsupp.single 1 (j - e 0) = e := by
          rw [show j - e 0 = e 1 by omega]; exact (exp_eq_single_add e).symm
        simp only [heq, ↓reduceIte, mul_one, coeffAt, dif_pos hcond]
      · intro a _ hne
        rw [toCoeff_h_pow n m a (j - a) e he]
        have hne' : Finsupp.single 0 a + Finsupp.single 1 (j - a) ≠ e := by
          intro heq
          have := (box_exp_eq a (j - a) e).mp heq
          exact hne this.1
        rw [if_neg hne', mul_zero]
      · intro hnot; exact absurd ha_mem hnot
    rw [hy_val, sub_self]
  · rw [toCoeff_eq_zero_of_mem_gr n m j x hx e he hdeg,
        toCoeff_eq_zero_of_mem_gr n m j y hy_mem e he hdeg, sub_self]

private lemma prodProjInt_eq_toCoeff (n m : ℕ) (x : ProdProjRing n m) :
    prodProjInt n m x =
      toCoeff n m (Finsupp.single 0 n + Finsupp.single 1 m) (by simp [boxMem]) x := by
  induction x using Quotient.inductionOn' with
  | h p => rfl

private lemma prodProjInt_h_pow (n m a b : ℕ) :
    prodProjInt n m (prodProjH1 n m ^ a * prodProjH2 n m ^ b) =
      if a = n ∧ b = m then 1 else 0 := by
  rw [prodProjInt_eq_toCoeff n m]
  exact (toCoeff_h_pow n m a b (Finsupp.single 0 n + Finsupp.single 1 m) (by simp [boxMem])).trans
    (by simp [box_exp_eq])

private lemma prodProj_h1_pow_zero (n m a : ℕ) (ha : n < a) :
    prodProjH1 n m ^ a = 0 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ha
  rw [hk, pow_add]
  have hz : prodProjH1 n m ^ (n + 1) = 0 := by
    change Ideal.Quotient.mk (prodProjIdeal n m) (MvPolynomial.X 0 ^ (n + 1)) = 0
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (by simp))
  rw [hz, zero_mul]

private lemma prodProj_h2_pow_zero (n m b : ℕ) (hb : m < b) :
    prodProjH2 n m ^ b = 0 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hb
  rw [hk, pow_add]
  have hz : prodProjH2 n m ^ (m + 1) = 0 := by
    change Ideal.Quotient.mk (prodProjIdeal n m) (MvPolynomial.X 1 ^ (m + 1)) = 0
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (by simp))
  rw [hz, zero_mul]

private lemma part2 (n m : ℕ) (d1 d2 : ℚ) (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) :
    (∀ x : ProdProjRing n m, ∃ f : ℕ →₀ ProdProjRing n m, (∀ j, f j ∈ prodProjGr n m j) ∧ x = f.sum fun _ y => y) ∧
    (∀ f : ℕ →₀ ProdProjRing n m, (∀ j, f j ∈ prodProjGr n m j) → (f.sum fun _ y => y) = 0 → ∀ j, f j = 0) ∧
    (∀ j, n + m < j → prodProjGr n m j = ⊥) ∧
    (∀ j x, x ∈ prodProjGr n m j → x * (d1 • prodProjH1 n m + d2 • prodProjH2 n m) ∈ prodProjGr n m (j + 1)) ∧
    (∀ j, j ≤ n + m → ∀ x ∈ prodProjGr n m j, (∀ y ∈ prodProjGr n m (n + m - j), prodProjInt n m (x * y) = 0) → x = 0) ∧
    (∀ j, 2 * j < n + m → ∀ x ∈ prodProjGr n m j, x * (d1 • prodProjH1 n m + d2 • prodProjH2 n m) = 0 → x = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    induction x using Quotient.inductionOn' with
    | h p =>
      classical
      let B := p.support.filter (boxMem n m)
      let term : (Fin 2 →₀ ℕ) → (ℕ →₀ ProdProjRing n m) := fun e =>
        Finsupp.single (e 0 + e 1) (MvPolynomial.coeff e p • (prodProjH1 n m ^ e 0 * prodProjH2 n m ^ e 1))
      let f : ℕ →₀ ProdProjRing n m := ∑ e ∈ B, term e
      refine ⟨f, ?_, ?_⟩
      · intro j
        change (∑ e ∈ B, term e) j ∈ prodProjGr n m j
        rw [Finsupp.finsetSum_apply]
        refine Submodule.sum_mem _ fun e _ => ?_
        by_cases hej : e 0 + e 1 = j
        · subst hej
          exact by
            simp only [term, Finsupp.single_eq_same]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e 0, e 1, rfl, rfl⟩)
        · simp only [term, Finsupp.single_eq_of_ne (Ne.symm hej)]; exact (prodProjGr n m j).zero_mem
      · change Ideal.Quotient.mk (prodProjIdeal n m) p = f.sum fun _ y => y
        rw [mk_eq_sum_box n m p]
        change ∑ e ∈ B, MvPolynomial.coeff e p • (prodProjH1 n m ^ e 0 * prodProjH2 n m ^ e 1) =
          ∑ j ∈ f.support, f j
        let S := B.image (fun e => e 0 + e 1)
        have hsupp : f.support ⊆ S := by
          intro j hj
          rw [Finsupp.mem_support_iff] at hj
          change (∑ e ∈ B, term e) j ≠ 0 at hj
          rw [Finsupp.finsetSum_apply] at hj
          obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
          have heq : e 0 + e 1 = j := by
            by_contra hne'
            exact hne (Finsupp.single_eq_of_ne (Ne.symm hne'))
          exact Finset.mem_image.mpr ⟨e, he, heq⟩
        calc ∑ e ∈ B,
              MvPolynomial.coeff e p • (prodProjH1 n m ^ e 0 * prodProjH2 n m ^ e 1)
            = ∑ j ∈ S, ∑ e ∈ B.filter (fun e => e 0 + e 1 = j),
                MvPolynomial.coeff e p • (prodProjH1 n m ^ e 0 * prodProjH2 n m ^ e 1) := by
              rw [Finset.sum_fiberwise_of_maps_to (fun e he => Finset.mem_image_of_mem _ he)]
          _ = ∑ j ∈ S, f j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              change _ = (∑ e ∈ B, term e) j
              rw [Finsupp.finsetSum_apply, Finset.sum_filter]
              refine Finset.sum_congr rfl fun e _ => ?_
              by_cases h : e 0 + e 1 = j
              · simp [term, h]
              · simp [term, h, Finsupp.single_eq_of_ne (Ne.symm h)]
          _ = ∑ j ∈ f.support, f j := by
              symm
              refine Finset.sum_subset hsupp fun j _ hj => by
                simpa [Finsupp.mem_support_iff] using hj
  · intro f hf hsum j
    apply eq_zero_of_toCoeff n m (f j)
    intro e he
    by_cases hdeg : e 0 + e 1 = j
    · have h0 : toCoeff n m e he (f.sum fun _ y => y) = 0 := by rw [hsum, map_zero]
      simp only [Finsupp.sum, map_sum] at h0
      by_cases hj : j ∈ f.support
      · rw [Finset.sum_eq_single j] at h0
        · exact h0
        · intro k _ hne
          exact toCoeff_eq_zero_of_mem_gr n m k (f k) (hf k) e he (by omega)
        · intro hnot; exact absurd hj hnot
      · have : f j = 0 := by simpa [Finsupp.mem_support_iff] using hj
        rw [this, map_zero]
    · exact toCoeff_eq_zero_of_mem_gr n m j (f j) (hf j) e he hdeg
  · intro j hj
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply eq_zero_of_toCoeff n m x
    intro e he
    exact toCoeff_eq_zero_of_mem_gr n m j x hx e he (by have := he.1; have := he.2; omega)
  · intro j x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨a, b, hab, rfl⟩
      have heq : prodProjH1 n m ^ a * prodProjH2 n m ^ b *
          (d1 • prodProjH1 n m + d2 • prodProjH2 n m) =
          d1 • (prodProjH1 n m ^ (a + 1) * prodProjH2 n m ^ b) +
          d2 • (prodProjH1 n m ^ a * prodProjH2 n m ^ (b + 1)) := by
        simp only [mul_add, mul_smul_comm, pow_succ]; ring
      rw [heq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a + 1, b, by omega, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, b + 1, by omega, rfl⟩))
    | zero => simp
    | add y z _ _ hy hz => rw [add_mul]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hy
  · intro j _ x hx horth
    apply eq_zero_of_toCoeff n m x
    intro e he
    by_cases hdeg : e 0 + e 1 = j
    · let y := prodProjH1 n m ^ (n - e 0) * prodProjH2 n m ^ (m - e 1)
      have hy : y ∈ prodProjGr n m (n + m - j) :=
        Submodule.subset_span ⟨n - e 0, m - e 1, by have := he.1; have := he.2; omega, rfl⟩
      have h0 : prodProjInt n m (x * y) = 0 := horth y hy
      rw [mem_gr_repr n m j x hx, Finset.sum_mul, map_sum] at h0
      rw [Finset.sum_eq_single (e 0)] at h0
      · have heq_prod :
            prodProjH1 n m ^ e 0 * prodProjH2 n m ^ (j - e 0) * y =
            prodProjH1 n m ^ n * prodProjH2 n m ^ m := by
          dsimp [y]
          rw [show j - e 0 = e 1 by omega]
          have h1 : prodProjH1 n m ^ e 0 * prodProjH1 n m ^ (n - e 0) = prodProjH1 n m ^ n := by
            rw [← pow_add, Nat.add_sub_cancel' he.1]
          have h2 : prodProjH2 n m ^ e 1 * prodProjH2 n m ^ (m - e 1) = prodProjH2 n m ^ m := by
            rw [← pow_add, Nat.add_sub_cancel' he.2]
          calc prodProjH1 n m ^ e 0 * prodProjH2 n m ^ e 1 *
                (prodProjH1 n m ^ (n - e 0) * prodProjH2 n m ^ (m - e 1))
              = (prodProjH1 n m ^ e 0 * prodProjH1 n m ^ (n - e 0)) *
                (prodProjH2 n m ^ e 1 * prodProjH2 n m ^ (m - e 1)) := by ring
            _ = prodProjH1 n m ^ n * prodProjH2 n m ^ m := by rw [h1, h2]
        rw [smul_mul_assoc, map_smul, heq_prod, prodProjInt_h_pow] at h0
        simp only [and_self, ↓reduceIte, smul_eq_mul, mul_one] at h0
        have hje : j - e 0 = e 1 := by omega
        have hcond : e 0 ≤ n ∧ e 0 ≤ j ∧ j - e 0 ≤ m := ⟨he.1, by omega, by rw [hje]; exact he.2⟩
        simp only [coeffAt, dif_pos hcond] at h0
        exact (congr_fun (congr_arg DFunLike.coe
          (toCoeff_congr (h1 := he) (h2 := by simp [boxMem]; exact ⟨he.1, by omega⟩)
            (by rw [hje]; exact exp_eq_single_add e))) x).trans h0
      · intro a ha hne
        have ha_prop := (Finset.mem_filter.mp ha).2
        have ha_lt : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
        rw [smul_mul_assoc, map_smul, smul_eq_mul]
        have hmul : prodProjH1 n m ^ a * prodProjH2 n m ^ (j - a) * y =
            prodProjH1 n m ^ (a + (n - e 0)) * prodProjH2 n m ^ ((j - a) + (m - e 1)) := by
          dsimp [y]; rw [pow_add, pow_add]; ring
        rw [hmul, prodProjInt_h_pow]
        have hne_pair : ¬ (a + (n - e 0) = n ∧ (j - a) + (m - e 1) = m) := by
          rintro ⟨h1, _⟩; have := he.1; omega
        simp [hne_pair]
      · intro hnot
        exfalso; apply hnot
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le he.1), ?_, ?_⟩
        · omega
        · have := he.2; omega
    · exact toCoeff_eq_zero_of_mem_gr n m j x hx e he hdeg
  · intro j hj x hx hmul
    let c : ℕ → ℚ := coeffAt n m j x
    have hcoeff_eq : ∀ a : ℕ, a ≤ n → j + 1 - a ≤ m →
        d1 * (if a = 0 then 0 else c (a - 1)) + d2 * c a = 0 := by
      intro a han hbm
      by_cases haj : a ≤ j + 1
      · let e : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 (j + 1 - a)
        have he : boxMem n m e := by constructor <;> simp [e] <;> omega
        have h0 : toCoeff n m e he (x * (d1 • prodProjH1 n m + d2 • prodProjH2 n m)) = 0 := by
          rw [hmul, map_zero]
        rw [mem_gr_repr n m j x hx, Finset.sum_mul, map_sum] at h0
        have hterm : ∀ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ j ∧ j - k ≤ m),
            toCoeff n m e he
              (c k • (prodProjH1 n m ^ k * prodProjH2 n m ^ (j - k)) *
                (d1 • prodProjH1 n m + d2 • prodProjH2 n m)) =
            (if k + 1 = a then d1 * c k else 0) + (if k = a then d2 * c k else 0) := by
          intro k hk
          have hkj : k ≤ j := (Finset.mem_filter.mp hk).2.1
          rw [smul_mul_assoc, mul_add, mul_smul_comm, mul_smul_comm]
          have p1 : prodProjH1 n m ^ k * prodProjH2 n m ^ (j - k) * prodProjH1 n m =
              prodProjH1 n m ^ (k + 1) * prodProjH2 n m ^ (j - k) := by rw [pow_succ]; ring
          have p2 : prodProjH1 n m ^ k * prodProjH2 n m ^ (j - k) * prodProjH2 n m =
              prodProjH1 n m ^ k * prodProjH2 n m ^ (j - k + 1) := by rw [pow_succ]; ring
          rw [p1, p2, map_smul, map_add, map_smul, map_smul,
              toCoeff_h_pow n m (k + 1) (j - k) e he,
              toCoeff_h_pow n m k (j - k + 1) e he]
          simp only [box_exp_eq, e, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
            add_zero, zero_add, smul_eq_mul]
          split_ifs <;> first | omega | ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib] at h0
        have hs1 : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ j ∧ j - k ≤ m),
            (if k + 1 = a then d1 * c k else 0) = d1 * (if a = 0 then 0 else c (a - 1)) := by
          by_cases ha0 : a = 0
          · subst ha0; simp
          · simp only [ha0, ↓reduceIte]
            by_cases hmem : a - 1 ∈ (Finset.range (n + 1)).filter (fun k => k ≤ j ∧ j - k ≤ m)
            · rw [Finset.sum_eq_single (a - 1)]
              · simp [show a - 1 + 1 = a by omega]
              · intro k _ hne; simp [show k + 1 ≠ a by omega]
              · intro hnot; exact absurd hmem hnot
            · have hzero : c (a - 1) = 0 := by
                simp only [c, coeffAt]
                split_ifs with hcond
                · exfalso; apply hmem
                  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcond.2⟩
                · rfl
              rw [hzero, mul_zero]
              refine Finset.sum_eq_zero fun k hk => ?_
              have hne : k + 1 ≠ a := by
                intro heq
                have : k = a - 1 := by omega
                exact hmem (this ▸ hk)
              simp [hne]
        have hs2 : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ j ∧ j - k ≤ m),
            (if k = a then d2 * c k else 0) = d2 * c a := by
          by_cases hmem : a ∈ (Finset.range (n + 1)).filter (fun k => k ≤ j ∧ j - k ≤ m)
          · rw [Finset.sum_eq_single a]
            · simp
            · intro k _ hne; simp [hne]
            · intro hnot; exact absurd hmem hnot
          · have hzero : c a = 0 := by
              simp only [c, coeffAt]
              split_ifs with hcond
              · exfalso; apply hmem
                exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcond.2⟩
              · rfl
            rw [hzero, mul_zero]
            refine Finset.sum_eq_zero fun k hk => ?_
            have hne : k ≠ a := fun heq => hmem (heq ▸ hk)
            simp [hne]
        rw [hs1, hs2] at h0
        exact h0
      · have h1 : (if a = 0 then 0 else c (a - 1)) = 0 := by
          split_ifs with ha0
          · rfl
          · simp only [c, coeffAt]; split_ifs <;> [omega; rfl]
        have h2 : c a = 0 := by simp only [c, coeffAt]; split_ifs <;> [omega; rfl]
        rw [h1, h2]; ring
    have hc_zero : ∀ a : ℕ, c a = 0 := by
      by_cases hjm : j < m
      · intro a
        induction a with
        | zero =>
          by_cases hn0 : 0 ≤ n
          · have h := hcoeff_eq 0 hn0 (by omega)
            simp only [↓reduceIte, mul_zero, zero_add] at h
            exact (mul_eq_zero.mp h).resolve_left hd2
          · omega
        | succ k ih =>
          by_cases hk : k + 1 ≤ n
          · by_cases hbk : j + 1 - (k + 1) ≤ m
            · have h := hcoeff_eq (k + 1) hk hbk
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ih, mul_zero, zero_add] at h
              exact (mul_eq_zero.mp h).resolve_left hd2
            · omega
          · simp only [c, coeffAt]; split_ifs <;> [omega; rfl]
      · have hjn : j < n := by omega
        have hdown : ∀ t a : ℕ, a + t = n + 1 → c a = 0 := by
          intro t
          induction t with
          | zero =>
            intro a ha; simp only [c, coeffAt]; split_ifs <;> [omega; rfl]
          | succ s ih =>
            intro a ha
            by_cases hcond : a ≤ n ∧ a ≤ j ∧ j - a ≤ m
            · have h := hcoeff_eq (a + 1) (by omega) (by omega)
              have hnext : c (a + 1) = 0 := ih (a + 1) (by omega)
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hnext, mul_zero, add_zero] at h
              exact (mul_eq_zero.mp h).resolve_left hd1
            · simp only [c, coeffAt, hcond, ↓reduceDIte]
        intro a
        by_cases ha : a ≤ n + 1
        · exact hdown (n + 1 - a) a (by omega)
        · simp only [c, coeffAt]; split_ifs <;> [omega; rfl]
    apply eq_zero_of_toCoeff n m x
    intro e he
    by_cases hdeg : e 0 + e 1 = j
    · have h0 := hc_zero (e 0)
      have hje : j - e 0 = e 1 := by omega
      have hcond : e 0 ≤ n ∧ e 0 ≤ j ∧ j - e 0 ≤ m := ⟨he.1, by omega, by rw [hje]; exact he.2⟩
      simp only [c, coeffAt, dif_pos hcond] at h0
      exact (congr_fun (congr_arg DFunLike.coe
        (toCoeff_congr (h1 := he) (h2 := by simp [boxMem]; exact ⟨he.1, by omega⟩)
          (by rw [hje]; exact exp_eq_single_add e))) x).trans h0
    · exact toCoeff_eq_zero_of_mem_gr n m j x hx e he hdeg

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_130369.main := by
  refine ⟨?_, ?_⟩
  · intro H G _ _ _ _ d hd Hgr Ggr iStar ω intT intX
      hH_ex hH_un hG_ex hG_un hH_top hG_top hω hmulω hi_gr hproj hPD_T hPD_X hHL hLHT
    exact part1 d hd Hgr Ggr iStar ω intT intX
      hH_ex hH_un hG_ex hG_un hH_top hG_top hω hmulω hi_gr hproj hPD_T hPD_X hHL hLHT
  · intro n m d1 d2 hd1 hd2
    exact part2 n m d1 d2 hd1 hd2

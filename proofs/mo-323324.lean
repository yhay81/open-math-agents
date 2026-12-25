import OMAStatements.S_mo_323324
import Mathlib

open OMA.S_mo_323324

namespace OMAMo323324Proof

private lemma pderiv_comm {k : Type} [Field k] (i j : Fin 2) (f : MvPolynomial (Fin 2) k) :
    pderiv2 k i (pderiv2 k j f) = pderiv2 k j (pderiv2 k i f) := by
  induction f using MvPolynomial.induction_on' with
  | add a b iha ihb => simp only [map_add, iha, ihb]
  | monomial m r =>
    simp only [pderiv2, Derivation.coeFn_coe, MvPolynomial.pderiv_monomial]
    by_cases hij : i = j
    · subst hij; rfl
    · ext d
      simp only [MvPolynomial.coeff_monomial]
      have hm_eq : m - Finsupp.single j 1 - Finsupp.single i 1 =
          m - Finsupp.single i 1 - Finsupp.single j 1 := by
        ext t; simp only [Finsupp.tsub_apply]; omega
      rw [hm_eq]
      split_ifs <;> (try simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne (Ne.symm hij), Nat.sub_zero]) <;> ring

private lemma pderiv_mul {k : Type} [Field k] (i : Fin 2) (f g : MvPolynomial (Fin 2) k) :
    pderiv2 k i (f * g) = pderiv2 k i f * g + f * pderiv2 k i g :=
  ((MvPolynomial.pderiv i).leibniz f g).trans (by simp [pderiv2, mul_comm, add_comm])

private lemma pderiv_coeff {k : Type} [Field k] (i : Fin 2) (f : MvPolynomial (Fin 2) k)
    (d : Fin 2 →₀ ℕ) :
    (pderiv2 k i f).coeff d = ((d i + 1 : ℕ) : k) * f.coeff (d + Finsupp.single i 1) := by
  induction f using MvPolynomial.induction_on' with
  | add a b iha ihb => simp only [map_add, MvPolynomial.coeff_add, iha, ihb, mul_add]
  | monomial m r =>
    show (MvPolynomial.pderiv i (MvPolynomial.monomial m r)).coeff d =
      ((d i + 1 : ℕ) : k) * (MvPolynomial.monomial m r).coeff (d + Finsupp.single i 1)
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases hm : m = d + Finsupp.single i 1
    · subst hm
      have hsub : d + Finsupp.single i 1 - Finsupp.single i 1 = d := by
        ext j; simp only [Finsupp.tsub_apply, Finsupp.add_apply]; omega
      rw [hsub, if_pos rfl, if_pos rfl, Finsupp.add_apply, Finsupp.single_eq_same]; ring
    · rw [if_neg hm, mul_zero]
      by_cases hs : m - Finsupp.single i 1 = d
      · by_cases hmi : m i = 0
        · simp [hmi]
        · exfalso; apply hm
          ext j; simp only [Finsupp.add_apply]
          have hj := congr_arg (fun t => t j) hs
          simp only [Finsupp.tsub_apply] at hj
          by_cases hji : j = i
          · subst hji; simp only [Finsupp.single_eq_same] at hj ⊢; omega
          · simp only [Finsupp.single_eq_of_ne hji] at hj ⊢; omega
      · simp [hs]

private lemma weyl_part (k : Type) [Field k] [CharZero k] :
    let x := weylX k; let d := weylD k
    (d.comp x - x.comp d = LinearMap.id) ∧
    (∀ m : ℕ, d.comp (x ^ m) - (x ^ m).comp d = (m : k) • (x ^ (m - 1))) ∧
    (∀ r : ℕ, (d ^ r).comp x - x.comp (d ^ r) = (r : k) • (d ^ (r - 1))) ∧
    (∀ (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → k),
      (∑ p ∈ s, c p • (x ^ p.1 * d ^ p.2) = 0) → ∀ p ∈ s, c p = 0) ∧
    (∀ (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → k),
      let P := ∑ p ∈ s, c p • (x ^ p.1 * d ^ p.2)
      P.comp x = x.comp P → P.comp d = d.comp P → ∃ r : k, P = r • LinearMap.id) := by
  intro x d
  have hxpow : ∀ (m : ℕ) (f : Polynomial k), (x ^ m) f = Polynomial.X ^ m * f := by
    intro m; induction m with
    | zero => intro f; simp
    | succ m ih =>
      intro f; rw [pow_succ', Module.End.mul_apply, ih]
      change Polynomial.X * (Polynomial.X ^ m * f) = Polynomial.X ^ (m + 1) * f
      rw [← mul_assoc, ← pow_succ']
  have hdx : d.comp x - x.comp d = LinearMap.id := by
    apply LinearMap.ext; intro f
    change Polynomial.derivative (Polynomial.X * f) - Polynomial.X * Polynomial.derivative f = f
    rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]; ring
  have hdxm : ∀ m : ℕ, d.comp (x ^ m) - (x ^ m).comp d = (m : k) • (x ^ (m - 1)) := by
    intro m; apply LinearMap.ext; intro f
    change Polynomial.derivative ((x ^ m) f) - (x ^ m) (Polynomial.derivative f) = (m : k) • (x ^ (m - 1)) f
    rw [hxpow, hxpow, hxpow, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
      Polynomial.smul_eq_C_mul]
    simp only [mul_assoc]; ring
  have hdrx : ∀ r : ℕ, (d ^ r).comp x - x.comp (d ^ r) = (r : k) • (d ^ (r - 1)) := by
    intro r; induction r with
    | zero => apply LinearMap.ext; intro f; simp
    | succ r ih =>
      apply LinearMap.ext; intro f
      have h1 : (d ^ (r + 1)) (x f) = (d ^ r) (d (x f)) := by
        rw [pow_succ, Module.End.mul_apply]
      have h2 : d (x f) = x (d f) + f := by
        have := congr_arg (fun T : Polynomial k →ₗ[k] Polynomial k => T f) hdx
        have : d (x f) - x (d f) = f := this
        linear_combination this
      have h3 : (d ^ r) (x (d f)) = x ((d ^ r) (d f)) + (r : k) • (d ^ (r - 1)) (d f) := by
        have := congr_arg (fun T : Polynomial k →ₗ[k] Polynomial k => T (d f)) ih
        have : (d ^ r) (x (d f)) - x ((d ^ r) (d f)) = (r : k) • (d ^ (r - 1)) (d f) := this
        exact sub_eq_iff_eq_add'.mp this
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, Nat.add_sub_cancel]
      rw [h1, h2, map_add, h3]
      have h4 : (d ^ r) (d f) = (d ^ (r + 1)) f := by rw [pow_succ, Module.End.mul_apply]
      rw [h4, add_assoc, add_sub_cancel_left]
      by_cases hr : r = 0
      · subst hr; simp
      · have h6 : (d ^ (r - 1)) (d f) = (d ^ r) f := by
          conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ, Module.End.mul_apply]
        rw [h6, Nat.cast_succ, add_smul, one_smul]
  have hd_pow_X : ∀ (j n : ℕ), (d ^ j) (Polynomial.X ^ n) =
      if j ≤ n then ((Nat.descFactorial n j : ℕ) : k) • Polynomial.X ^ (n - j) else 0 := by
    intro j; induction j with
    | zero => intro n; simp
    | succ j ih =>
      intro n
      rw [pow_succ', Module.End.mul_apply, ih n]
      split_ifs with h1 h2
      · rw [map_smul]
        change ((Nat.descFactorial n j : ℕ) : k) • Polynomial.derivative (Polynomial.X ^ (n - j)) = _
        rw [Polynomial.derivative_X_pow, show Polynomial.C ((n - j : ℕ) : k) * Polynomial.X ^ (n - j - 1) =
            ((n - j : ℕ) : k) • Polynomial.X ^ (n - j - 1) from by rw [Polynomial.smul_eq_C_mul],
          smul_smul, show n - j - 1 = n - (j + 1) by omega,
          show Nat.descFactorial n (j + 1) = Nat.descFactorial n j * (n - j) by
            rw [Nat.descFactorial_succ, mul_comm]]
        push_cast; rfl
      · have hnj : n = j := by omega
        subst hnj; simp only [Nat.sub_self, pow_zero, map_smul]
        have : d 1 = 0 := Polynomial.derivative_one
        rw [this, smul_zero]
      · omega
      · exact map_zero d
  have hlin : ∀ (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → k),
      (∑ p ∈ s, c p • (x ^ p.1 * d ^ p.2) = 0) → ∀ p ∈ s, c p = 0 := by
    classical
    intro s c hsum
    by_contra hne; push Not at hne
    obtain ⟨p0, hp0s, hp0ne⟩ := hne
    let t := s.filter fun p => c p ≠ 0
    have htn : t.Nonempty := ⟨p0, Finset.mem_filter.mpr ⟨hp0s, hp0ne⟩⟩
    obtain ⟨jmin, hjmin_mem, hjmin_le⟩ := Finset.exists_min_image t Prod.snd htn
    have hev : (∑ p ∈ t, c p • (x ^ p.1 * d ^ p.2)) (Polynomial.X ^ jmin.2) = 0 := by
      have : ∑ p ∈ t, c p • (x ^ p.1 * d ^ p.2) = ∑ p ∈ s, c p • (x ^ p.1 * d ^ p.2) :=
        Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnt => by
          have : c p = 0 := by
            by_contra h; exact hnt (Finset.mem_filter.mpr ⟨hp, h⟩)
          simp [this]
      rw [this, hsum]; rfl
    rw [LinearMap.sum_apply] at hev
    let t0 := t.filter fun p => p.2 = jmin.2
    have hpoly : ∑ p ∈ t0, (c p * ((Nat.factorial jmin.2 : ℕ) : k)) • (Polynomial.X : Polynomial k) ^ p.1 = 0 := by
      rw [← hev]
      symm
      calc ∑ p ∈ t, (c p • (x ^ p.1 * d ^ p.2)) (Polynomial.X ^ jmin.2)
          = ∑ p ∈ t0, (c p • (x ^ p.1 * d ^ p.2)) (Polynomial.X ^ jmin.2) := by
              symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnt => ?_
              have hge : jmin.2 ≤ p.2 := hjmin_le p hp
              have hneq : p.2 ≠ jmin.2 := fun h => hnt (Finset.mem_filter.mpr ⟨hp, h⟩)
              have hgt : ¬ (p.2 ≤ jmin.2) := by omega
              simp [Module.End.mul_apply, hd_pow_X, hgt]
        _ = ∑ p ∈ t0, (c p * ((Nat.factorial jmin.2 : ℕ) : k)) • Polynomial.X ^ p.1 := by
              refine Finset.sum_congr rfl fun p hp => ?_
              have heq : p.2 = jmin.2 := (Finset.mem_filter.mp hp).2
              simp only [LinearMap.smul_apply, Module.End.mul_apply, heq, hd_pow_X, le_rfl,
                ite_true, Nat.sub_self, pow_zero, hxpow,
                Nat.descFactorial_self, mul_smul_comm, mul_one, smul_smul]
    have hc := congr_arg (fun q : Polynomial k => q.coeff jmin.1) hpoly
    rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Finset.sum_eq_single jmin] at hc
    · simp only [Polynomial.coeff_smul, Polynomial.coeff_X_pow, ite_true, smul_eq_mul, mul_one] at hc
      have hfac_ne : ((Nat.factorial jmin.2 : ℕ) : k) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero jmin.2)
      exact (Finset.mem_filter.mp hjmin_mem).2 ((mul_eq_zero.mp hc).resolve_right hfac_ne)
    · intro p hp hne'
      have hne1 : p.1 ≠ jmin.1 := fun h => hne' (Prod.ext h (Finset.mem_filter.mp hp).2)
      simp [Polynomial.coeff_smul, Polynomial.coeff_X_pow, Ne.symm hne1]
    · intro h; exact (h (Finset.mem_filter.mpr ⟨hjmin_mem, rfl⟩)).elim
  have hcent : ∀ (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → k),
      let P := ∑ p ∈ s, c p • (x ^ p.1 * d ^ p.2)
      P.comp x = x.comp P → P.comp d = d.comp P → ∃ r : k, P = r • LinearMap.id := by
    intro s c P hPx hPd
    have hcomm_x : P.comp x - x.comp P = 0 := sub_eq_zero.mpr hPx
    have hcomm_d : d.comp P - P.comp d = 0 := sub_eq_zero.mpr hPd.symm
    have hPx_exp : P.comp x - x.comp P =
        ∑ p ∈ s.filter (fun p => 0 < p.2), (c p * (p.2 : k)) • (x ^ p.1 * d ^ (p.2 - 1)) := by
      apply LinearMap.ext; intro f
      have hL : (P.comp x - x.comp P) f = ∑ p ∈ s, (c p • ((x ^ p.1 * d ^ p.2).comp x - x.comp (x ^ p.1 * d ^ p.2))) f := by
        simp only [P, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply,
          LinearMap.smul_apply, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
      rw [hL, Finset.sum_filter, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hxcomm : x.comp (x ^ p.1) = (x ^ p.1).comp x := by
        apply LinearMap.ext; intro g; change Polynomial.X * (x ^ p.1) g = (x ^ p.1) (Polynomial.X * g)
        rw [hxpow, hxpow]; ring
      have heq_p : (x ^ p.1 * d ^ p.2).comp x - x.comp (x ^ p.1 * d ^ p.2) =
          (p.2 : k) • (x ^ p.1 * d ^ (p.2 - 1)) := by
        apply LinearMap.ext; intro g
        have h1 : (d ^ p.2) (x g) - x ((d ^ p.2) g) = (p.2 : k) • (d ^ (p.2 - 1)) g :=
          congr_arg (fun T : Polynomial k →ₗ[k] Polynomial k => T g) (hdrx p.2)
        have h2 : x ((x ^ p.1) ((d ^ p.2) g)) = (x ^ p.1) (x ((d ^ p.2) g)) :=
          congr_arg (fun T : Polynomial k →ₗ[k] Polynomial k => T ((d ^ p.2) g)) hxcomm
        change (x ^ p.1) ((d ^ p.2) (x g)) - x ((x ^ p.1) ((d ^ p.2) g)) =
          (p.2 : k) • (x ^ p.1) ((d ^ (p.2 - 1)) g)
        rw [h2, ← map_sub, h1, map_smul]
      rw [heq_p, smul_smul]
      by_cases hpos : 0 < p.2
      · rw [if_pos hpos]
      · have hz : p.2 = 0 := by omega
        simp [hz]
    have hPd_exp : d.comp P - P.comp d =
        ∑ p ∈ s.filter (fun p => 0 < p.1), (c p * (p.1 : k)) • (x ^ (p.1 - 1) * d ^ p.2) := by
      apply LinearMap.ext; intro f
      have hL : (d.comp P - P.comp d) f = ∑ p ∈ s, (c p • (d.comp (x ^ p.1 * d ^ p.2) - (x ^ p.1 * d ^ p.2).comp d)) f := by
        simp only [P, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply,
          LinearMap.smul_apply, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
      rw [hL, Finset.sum_filter, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hdcomm : (d ^ p.2).comp d = d.comp (d ^ p.2) := by
        rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← pow_succ, ← pow_succ']
      have heq_p : d.comp (x ^ p.1 * d ^ p.2) - (x ^ p.1 * d ^ p.2).comp d =
          (p.1 : k) • (x ^ (p.1 - 1) * d ^ p.2) := by
        apply LinearMap.ext; intro g
        have h1 : d ((x ^ p.1) ((d ^ p.2) g)) - (x ^ p.1) (d ((d ^ p.2) g)) = (p.1 : k) • (x ^ (p.1 - 1)) ((d ^ p.2) g) :=
          congr_arg (fun T : Polynomial k →ₗ[k] Polynomial k => T ((d ^ p.2) g)) (hdxm p.1)
        have h2 : (d ^ p.2) (d g) = d ((d ^ p.2) g) :=
          congr_arg (fun T : Polynomial k →ₗ[k] Polynomial k => T g) hdcomm
        change d ((x ^ p.1) ((d ^ p.2) g)) - (x ^ p.1) ((d ^ p.2) (d g)) =
          (p.1 : k) • (x ^ (p.1 - 1)) ((d ^ p.2) g)
        rw [h2]; exact h1
      rw [heq_p, smul_smul]
      by_cases hpos : 0 < p.1
      · rw [if_pos hpos]
      · have hz : p.1 = 0 := by omega
        simp [hz]
    have hc_j0 : ∀ p ∈ s, 0 < p.2 → c p = 0 := by
      intro p hp hpos
      let s' := (s.filter fun q => 0 < q.2).image fun q => (q.1, q.2 - 1)
      let c' : ℕ × ℕ → k := fun q => c (q.1, q.2 + 1) * ((q.2 + 1 : ℕ) : k)
      have heq : ∑ q ∈ s', c' q • (x ^ q.1 * d ^ q.2) = 0 := by
        rw [← hcomm_x, hPx_exp]
        symm
        refine Finset.sum_bij (fun q _ => (q.1, q.2 - 1)) ?_ ?_ ?_ ?_
        · intro q hq; exact Finset.mem_image_of_mem _ hq
        · intro q1 hq1 q2 hq2 he
          have h1 := (Finset.mem_filter.mp hq1).2
          have h2 := (Finset.mem_filter.mp hq2).2
          rcases Prod.mk.inj he with ⟨hf, hs⟩
          exact Prod.ext hf (by omega)
        · intro q hq; rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩
        · intro q hq
          have hpos' := (Finset.mem_filter.mp hq).2
          simp only [c', show q.2 - 1 + 1 = q.2 by omega]
      have h0 := hlin s' c' heq (p.1, p.2 - 1) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hpos⟩))
      simp only [c', show p.2 - 1 + 1 = p.2 by omega] at h0
      exact (mul_eq_zero.mp h0).resolve_right (by exact_mod_cast hpos.ne')
    have hc_i0 : ∀ p ∈ s, 0 < p.1 → c p = 0 := by
      intro p hp hpos
      let s' := (s.filter fun q => 0 < q.1).image fun q => (q.1 - 1, q.2)
      let c' : ℕ × ℕ → k := fun q => c (q.1 + 1, q.2) * ((q.1 + 1 : ℕ) : k)
      have heq : ∑ q ∈ s', c' q • (x ^ q.1 * d ^ q.2) = 0 := by
        rw [← hcomm_d, hPd_exp]
        symm
        refine Finset.sum_bij (fun q _ => (q.1 - 1, q.2)) ?_ ?_ ?_ ?_
        · intro q hq; exact Finset.mem_image_of_mem _ hq
        · intro q1 hq1 q2 hq2 he
          have h1 := (Finset.mem_filter.mp hq1).2
          have h2 := (Finset.mem_filter.mp hq2).2
          rcases Prod.mk.inj he with ⟨hf, hs⟩
          exact Prod.ext (by omega) hs
        · intro q hq; rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩
        · intro q hq
          have hpos' := (Finset.mem_filter.mp hq).2
          simp only [c', show q.1 - 1 + 1 = q.1 by omega]
      have h0 := hlin s' c' heq (p.1 - 1, p.2) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, hpos⟩))
      simp only [c', show p.1 - 1 + 1 = p.1 by omega] at h0
      exact (mul_eq_zero.mp h0).resolve_right (by exact_mod_cast hpos.ne')
    refine ⟨if (0, 0) ∈ s then c (0, 0) else 0, ?_⟩
    by_cases h00 : (0, 0) ∈ s
    · simp only [P, if_pos h00]
      rw [Finset.sum_eq_single (0, 0)]
      · simp; rfl
      · intro p hp hne
        have hpos : 0 < p.1 ∨ 0 < p.2 := by
          by_contra hall; push Not at hall
          exact hne (Prod.ext (by omega) (by omega))
        rcases hpos with h1 | h2
        · simp [hc_i0 p hp h1]
        · simp [hc_j0 p hp h2]
      · intro h; exact absurd h00 h
    · simp only [P, if_neg h00, zero_smul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hne : p ≠ (0, 0) := fun h => h00 (h ▸ hp)
      have hpos : 0 < p.1 ∨ 0 < p.2 := by
        by_contra hall; push Not at hall
        exact hne (Prod.ext (by omega) (by omega))
      rcases hpos with h1 | h2
      · simp [hc_i0 p hp h1]
      · simp [hc_j0 p hp h2]
  exact ⟨hdx, hdxm, hdrx, hlin, hcent⟩

private lemma derham_part (k : Type) [Field k] [CharZero k] :
    let P2 := MvPolynomial (Fin 2) k
    let d0 : P2 → P2 × P2 := fun f => (pderiv2 k 0 f, pderiv2 k 1 f)
    let d1 : P2 × P2 → P2 := fun p => pderiv2 k 0 p.2 - pderiv2 k 1 p.1
    let δ2 : P2 → P2 × P2 := fun h => (pderiv2 k 1 h, -pderiv2 k 0 h)
    let δ1 : P2 × P2 → P2 := fun p => pderiv2 k 0 p.1 + pderiv2 k 1 p.2
    let star1 : P2 × P2 → P2 × P2 := fun p => (p.2, -p.1)
    (∀ f : P2, d1 (d0 f) = 0) ∧
    (∀ h : P2, δ1 (δ2 h) = 0) ∧
    (∀ p : P2 × P2, star1 (star1 p) = -p) ∧
    (∀ f : P2, star1 (d0 f) = δ2 f) ∧
    (∀ p : P2 × P2, d1 p = δ1 (star1 p)) ∧
    (∀ f : P2, d0 f = 0 ↔ ∃ c : k, f = MvPolynomial.C c) ∧
    (∀ p : P2 × P2, d1 p = 0 → ∃ f : P2, d0 f = p) ∧
    (∀ h : P2, ∃ p : P2 × P2, d1 p = h) ∧
    (∀ h : P2, δ2 h = 0 ↔ ∃ c : k, h = MvPolynomial.C c) ∧
    (∀ p : P2 × P2, δ1 p = 0 → ∃ h : P2, δ2 h = p) ∧
    (∀ f : P2, ∃ p : P2 × P2, δ1 p = f) := by
  intro P2 d0 d1 δ2 δ1 star1
  have h10 : ∀ f : P2, d1 (d0 f) = 0 := fun f => sub_eq_zero.mpr (pderiv_comm 0 1 f)
  have hδ10 : ∀ h : P2, δ1 (δ2 h) = 0 := fun h => by
    change pderiv2 k 0 (pderiv2 k 1 h) + pderiv2 k 1 (-pderiv2 k 0 h) = 0
    rw [map_neg, pderiv_comm 0 1 h, add_neg_cancel]
  have hs2 : ∀ p : P2 × P2, star1 (star1 p) = -p := fun ⟨a, b⟩ => Prod.ext rfl rfl
  have hsd0 : ∀ f : P2, star1 (d0 f) = δ2 f := fun f => Prod.ext rfl rfl
  have hsd1 : ∀ p : P2 × P2, d1 p = δ1 (star1 p) := fun ⟨a, b⟩ => by
    change pderiv2 k 0 b - pderiv2 k 1 a = pderiv2 k 0 b + pderiv2 k 1 (-a)
    rw [map_neg]; ring
  -- Formal integration in variable i: I_i(monomial m r) = (r / (m i + 1)) * monomial (m + e_i) 1
  let intVarFun (i : Fin 2) (f : P2) : P2 :=
    ∑ m ∈ f.support, MvPolynomial.monomial (m + Finsupp.single i 1) (f.coeff m / ((m i + 1 : ℕ) : k))
  have hint_coeff_fun : ∀ (i : Fin 2) (f : P2) (d : Fin 2 →₀ ℕ),
      (intVarFun i f).coeff d = if 0 < d i then f.coeff (d - Finsupp.single i 1) / (d i : k) else 0 := by
    intro i f d
    change (∑ m ∈ f.support,
      MvPolynomial.monomial (m + Finsupp.single i 1) (f.coeff m / ((m i + 1 : ℕ) : k))).coeff d = _
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    by_cases hpos : 0 < d i
    · rw [if_pos hpos]
      let m0 := d - Finsupp.single i 1
      have hm0_add : m0 + Finsupp.single i 1 = d := by
        ext j; simp only [m0, Finsupp.add_apply, Finsupp.tsub_apply]
        by_cases hji : j = i
        · subst hji; simp only [Finsupp.single_eq_same]; omega
        · simp only [Finsupp.single_eq_of_ne hji]; omega
      by_cases hmem : m0 ∈ f.support
      · rw [Finset.sum_eq_single m0]
        · rw [if_pos hm0_add, show m0 i + 1 = d i by
            have := congr_arg (fun t => t i) hm0_add; simp at this; exact this]
        · intro m _ hm; rw [if_neg]; intro heq; apply hm
          ext j; have h1 := congr_arg (fun t => t j) heq; have h2 := congr_arg (fun t => t j) hm0_add
          simp only [Finsupp.add_apply] at h1 h2; omega
        · intro h; exact absurd hmem h
      · rw [MvPolynomial.notMem_support_iff.mp hmem, zero_div, Finset.sum_eq_zero]
        intro m hm; rw [if_neg]; intro heq; apply hmem
        have : m = m0 := by
          ext j; have h1 := congr_arg (fun t => t j) heq; have h2 := congr_arg (fun t => t j) hm0_add
          simp only [Finsupp.add_apply] at h1 h2; omega
        rwa [← this]
    · rw [if_neg hpos, Finset.sum_eq_zero]
      intro m _; rw [if_neg]; intro heq; have := congr_arg (fun t => t i) heq; simp at this; omega
  let intVar (i : Fin 2) : P2 →ₗ[k] P2 :=
    { toFun := intVarFun i
      map_add' := fun a b => by
        ext d; rw [MvPolynomial.coeff_add, hint_coeff_fun, hint_coeff_fun, hint_coeff_fun, MvPolynomial.coeff_add]
        split_ifs <;> simp [add_div]
      map_smul' := fun s a => by
        ext d; rw [RingHom.id_apply, MvPolynomial.coeff_smul, hint_coeff_fun, hint_coeff_fun, MvPolynomial.coeff_smul]
        split_ifs <;> simp [smul_eq_mul, mul_div_assoc] }
  have hint_coeff : ∀ (i : Fin 2) (f : P2) (d : Fin 2 →₀ ℕ),
      (intVar i f).coeff d = if 0 < d i then f.coeff (d - Finsupp.single i 1) / (d i : k) else 0 :=
    hint_coeff_fun
  have hpderiv_int_same : ∀ (i : Fin 2) (f : P2), pderiv2 k i (intVar i f) = f := by
    intro i f; ext d; rw [pderiv_coeff, hint_coeff]
    have hpos : 0 < ((d + Finsupp.single i 1 : Fin 2 →₀ ℕ) i) := by simp
    rw [if_pos hpos]
    have hsub : d + Finsupp.single i 1 - Finsupp.single i 1 = d := by
      ext j; simp only [Finsupp.tsub_apply, Finsupp.add_apply]; omega
    rw [hsub, Finsupp.add_apply, Finsupp.single_eq_same]
    have hne : ((d i + 1 : ℕ) : k) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d i)
    exact mul_div_cancel₀ _ hne
  have hpderiv_int_ne : ∀ (i j : Fin 2), i ≠ j → ∀ (f : P2), pderiv2 k i (intVar j f) = intVar j (pderiv2 k i f) := by
    intro i j hij f; ext d; rw [pderiv_coeff, hint_coeff, hint_coeff]
    have hval : ((d + Finsupp.single i 1 : Fin 2 →₀ ℕ) j) = d j := by simp [Finsupp.single_eq_of_ne hij.symm]
    rw [hval]
    by_cases hpos : 0 < d j
    · rw [if_pos hpos, if_pos hpos, pderiv_coeff]
      have hval2 : ((d - Finsupp.single j 1 : Fin 2 →₀ ℕ) i) = d i := by simp [Finsupp.single_eq_of_ne hij]
      have hadd_sub : d + Finsupp.single i 1 - Finsupp.single j 1 = d - Finsupp.single j 1 + Finsupp.single i 1 := by
        ext t; simp only [Finsupp.tsub_apply, Finsupp.add_apply]
        by_cases hti : t = i <;> by_cases htj : t = j
        · exact absurd (hti.symm.trans htj) hij
        · subst hti; simp [Finsupp.single_eq_of_ne hij]
        · subst htj; simp [Finsupp.single_eq_of_ne hij.symm]
        · simp [Finsupp.single_eq_of_ne hti, Finsupp.single_eq_of_ne htj]
      rw [hval2, hadd_sub, mul_div_assoc]
    · rw [if_neg hpos, if_neg hpos, mul_zero]
  have hH0 : ∀ f : P2, d0 f = 0 ↔ ∃ c : k, f = MvPolynomial.C c := by
    intro f; constructor
    · intro h
      have h0 : pderiv2 k 0 f = 0 := congr_arg Prod.fst h
      have h1 : pderiv2 k 1 f = 0 := congr_arg Prod.snd h
      refine ⟨f.coeff 0, ?_⟩; ext d
      rw [MvPolynomial.coeff_C]
      by_cases hd : d = 0
      · subst hd; simp
      · rw [if_neg (Ne.symm hd)]
        by_cases h0pos : 0 < d 0
        · let d' := d - Finsupp.single 0 1
          have hc := congr_arg (fun q : P2 => q.coeff d') h0
          rw [pderiv_coeff, MvPolynomial.coeff_zero] at hc
          have hadd : d' + Finsupp.single 0 1 = d := by
            ext j; by_cases hj : j = 0 <;> simp [d', hj]; omega
          rw [hadd] at hc
          exact (mul_eq_zero.mp hc).resolve_left (by exact_mod_cast Nat.succ_ne_zero (d' 0))
        · have h1pos : 0 < d 1 := by
            by_contra h1z; apply hd; ext j; fin_cases j <;> simp <;> omega
          let d' := d - Finsupp.single 1 1
          have hc := congr_arg (fun q : P2 => q.coeff d') h1
          rw [pderiv_coeff, MvPolynomial.coeff_zero] at hc
          have hadd : d' + Finsupp.single 1 1 = d := by
            ext j; by_cases hj : j = 1 <;> simp [d', hj]; omega
          rw [hadd] at hc
          exact (mul_eq_zero.mp hc).resolve_left (by exact_mod_cast Nat.succ_ne_zero (d' 1))
    · rintro ⟨c, rfl⟩; exact Prod.ext MvPolynomial.pderiv_C MvPolynomial.pderiv_C
  have hH1 : ∀ p : P2 × P2, d1 p = 0 → ∃ f : P2, d0 f = p := by
    rintro ⟨a, b⟩ hcl
    have heq : pderiv2 k 0 b = pderiv2 k 1 a := sub_eq_zero.mp hcl
    let f : P2 := intVar 0 a + intVar 1 (b - pderiv2 k 1 (intVar 0 a))
    have h0 : pderiv2 k 0 f = a := by
      simp only [f, map_add, hpderiv_int_same, hpderiv_int_ne 0 1 (by decide), map_sub,
        pderiv_comm 0 1 (intVar 0 a), hpderiv_int_same, heq, sub_self, map_zero, add_zero]
    have h1 : pderiv2 k 1 f = b := by
      simp only [f, map_add, hpderiv_int_same]; abel
    exact ⟨f, Prod.ext h0 h1⟩
  have hH2 : ∀ h : P2, ∃ p : P2 × P2, d1 p = h := fun h =>
    ⟨(0, intVar 0 h), by change pderiv2 k 0 (intVar 0 h) - pderiv2 k 1 0 = h; rw [hpderiv_int_same, map_zero, sub_zero]⟩
  refine ⟨h10, hδ10, hs2, hsd0, hsd1, hH0, hH1, hH2, ?_, ?_, ?_⟩
  · intro h; rw [← hsd0 h]; constructor
    · intro hz; exact (hH0 h).mp (by
        have := congr_arg star1 hz; rw [hs2, show star1 0 = 0 from Prod.ext rfl neg_zero] at this; exact neg_eq_zero.mp this)
    · rintro ⟨c, rfl⟩; rw [(hH0 _).mpr ⟨c, rfl⟩]; exact Prod.ext rfl neg_zero
  · rintro ⟨a, b⟩ hcl
    have hcl' : d1 (star1 (a, b)) = 0 := by
      rw [hsd1, hs2]
      change pderiv2 k 0 (-a) + pderiv2 k 1 (-b) = 0
      rw [map_neg, map_neg, show -pderiv2 k 0 a + -pderiv2 k 1 b = -(pderiv2 k 0 a + pderiv2 k 1 b) by abel]
      exact neg_eq_zero.mpr hcl
    obtain ⟨h, hh⟩ := hH1 (star1 (a, b)) hcl'
    refine ⟨-h, ?_⟩
    have hneg : δ2 (-h) = -δ2 h := Prod.ext (map_neg _ _) (by change -pderiv2 k 0 (-h) = -(-pderiv2 k 0 h); rw [map_neg])
    rw [hneg, ← hsd0 h, hh, hs2, neg_neg]
  · intro f
    obtain ⟨p, hp⟩ := hH2 f
    refine ⟨star1 p, ?_⟩
    exact (hsd1 p).symm.trans hp

private lemma bracket_part (k : Type) [Field k] [CharZero k] :
    let P2 := MvPolynomial (Fin 2) k
    (sympBracket k (MvPolynomial.X 1) (MvPolynomial.X 0) = 1) ∧
    (∀ f g : P2, sympBracket k f g = -sympBracket k g f) ∧
    (∀ f g h : P2, sympBracket k f (g * h) = sympBracket k f g * h + g * sympBracket k f h) ∧
    (∀ f g h : P2,
      sympBracket k f (sympBracket k g h) +
      sympBracket k g (sympBracket k h f) +
      sympBracket k h (sympBracket k f g) = 0) := by
  intro P2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [sympBracket, pderiv2, Derivation.coeFn_coe, MvPolynomial.pderiv_X,
      Pi.single_apply]; norm_num
  · intro f g; simp only [sympBracket]; ring
  · intro f g h; unfold sympBracket; rw [pderiv_mul, pderiv_mul]; ring
  · intro f g h
    simp only [sympBracket, map_sub, pderiv_mul]
    rw [pderiv_comm 1 0 f, pderiv_comm 1 0 g, pderiv_comm 1 0 h]
    ring

end OMAMo323324Proof

theorem OMA.solution : type_of% @OMA.S_mo_323324.main :=
  fun k _ _ => ⟨OMAMo323324Proof.weyl_part k, OMAMo323324Proof.bracket_part k, OMAMo323324Proof.derham_part k⟩

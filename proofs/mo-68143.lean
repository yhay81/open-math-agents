import OMAStatements.S_mo_68143

open OMA.S_mo_68143 Quaternion

private lemma toZMod_eq_zero_iff_dvd {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private lemma norm_eq_one_of_not_dvd {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (h : ¬ (p : ℤ_[p]) ∣ x) :
    ‖x‖ = 1 :=
  le_antisymm (PadicInt.norm_le_one x) (not_lt.mp fun hlt => h ((PadicInt.norm_lt_one_iff_dvd x).mp hlt))

private lemma sum_two_sq_of_actsOnPlane {p : ℕ} {K : Type} [Field K]
    (hnsq : ¬ IsSquare (-1 : K)) (h : ActsOnPlane p K) :
    ∃ x y : K, x ^ 2 + y ^ 2 = -(p : K) := by
  obtain ⟨ρ⟩ := h
  let iq : FrobeniusOrder p := ⟨0, 1, 0, 0⟩
  let jq : FrobeniusOrder p := ⟨0, 0, 1, 0⟩
  have hi2 : iq * iq = -1 := by ext <;> simp [iq]
  have hj2 : jq * jq = -(p : FrobeniusOrder p) := by ext <;> simp [jq]
  have hji : jq * iq = -(iq * jq) := by ext <;> simp [iq, jq]
  let A : Module.End K (Fin 2 → K) := ρ iq
  let B : Module.End K (Fin 2 → K) := ρ jq
  have hA2 : ∀ u, A (A u) = -u := fun u => by
    have := congrArg (fun f : Module.End K (Fin 2 → K) => f u) (show A * A = -1 by
      change ρ iq * ρ iq = -1; rw [← map_mul, hi2, map_neg, map_one])
    simpa using this
  have hB2 : ∀ u, B (B u) = -(p : K) • u := fun u => by
    have hmul : B * B = -(p : Module.End K (Fin 2 → K)) := by
      change ρ jq * ρ jq = -(p : Module.End K (Fin 2 → K))
      rw [← map_mul, hj2, map_neg, map_natCast]
    have := congrArg (fun f : Module.End K (Fin 2 → K) => f u) hmul
    ext k
    have hk := congrFun this k
    simpa [Module.End.mul_apply, neg_smul] using hk
  have hBA : ∀ u, B (A u) = -A (B u) := fun u => by
    have := congrArg (fun f : Module.End K (Fin 2 → K) => f u) (show B * A = -(A * B) by
      change ρ jq * ρ iq = -(ρ iq * ρ jq); rw [← map_mul, hji, map_neg, map_mul])
    simpa [Module.End.mul_apply] using this
  let v : Fin 2 → K := ![1, 0]
  have hv_ne : v ≠ 0 := fun h0 => one_ne_zero (congrFun h0 0)
  let w : Fin 2 → K := A v
  have hli : ∀ a b : K, a • v + b • w = 0 → a = 0 ∧ b = 0 := fun a b hab => by
    by_cases hb : b = 0
    · refine ⟨?_, hb⟩
      rw [hb, zero_smul, add_zero] at hab
      exact (smul_eq_zero.mp hab).resolve_right hv_ne
    · exfalso; apply hnsq
      have hw : w = (-(a / b)) • v := by
        have h1 : b • w = -(a • v) := eq_neg_of_add_eq_zero_right hab
        have h2 := congrArg (fun u => b⁻¹ • u) h1
        simp only [inv_smul_smul₀ hb, smul_neg, smul_smul] at h2
        rw [h2, neg_smul]; congr 2; ring
      have hsq : (-(a / b)) ^ 2 • v = -v := by
        calc (-(a / b)) ^ 2 • v = (-(a / b)) • (-(a / b)) • v := by rw [smul_smul, sq]
          _ = (-(a / b)) • w := by rw [← hw]
          _ = A ((-(a / b)) • v) := (map_smul A _ _).symm
          _ = A (A v) := by rw [← hw]
          _ = -v := hA2 v
      have : ((-(a / b)) ^ 2 + 1) • v = 0 := by rw [add_smul, one_smul, hsq, neg_add_cancel]
      have h0 : (-(a / b)) ^ 2 + 1 = 0 := (smul_eq_zero.mp this).resolve_right hv_ne
      refine ⟨-(a / b), ?_⟩
      linear_combination -h0
  have hdet : v 0 * w 1 - v 1 * w 0 ≠ 0 := by
    intro hd
    have hw1 : w 1 = 0 := by simpa [v] using hd
    have : (-w 0) • v + (1 : K) • w = 0 := by
      ext k; fin_cases k <;> simp [v, hw1]
    exact one_ne_zero (hli (-w 0) 1 this).2
  let x : K := (B v) 0 - w 0 * ((B v) 1 / w 1)
  let y : K := (B v) 1 / w 1
  have hw1_ne : w 1 ≠ 0 := by simpa [v] using hdet
  have hBv : B v = x • v + y • w := by
    ext k; fin_cases k
    · simp [v, x, y]; ring
    · simp [v, x, y]; field_simp [hw1_ne]
  have hcalc : -(p : K) • v = (x ^ 2 + y ^ 2) • v := by
    calc -(p : K) • v = B (B v) := (hB2 v).symm
      _ = B (x • v + y • w) := by rw [hBv]
      _ = x • B v + y • B (A v) := by rw [map_add, map_smul, map_smul]
      _ = x • (x • v + y • w) + y • (-A (x • v + y • w)) := by rw [hBA, hBv]
      _ = x • (x • v + y • w) - y • A (x • v + y • w) := by rw [smul_neg, sub_eq_add_neg]
      _ = x • (x • v + y • w) - y • (x • A v + y • A (A v)) := by
          rw [map_add, map_smul, map_smul]
      _ = x • (x • v + y • w) - y • (x • w + y • (-v)) := by rw [hA2]
      _ = (x ^ 2 + y ^ 2) • v := by
          ext k; fin_cases k <;> simp <;> ring
  have hzero : (x ^ 2 + y ^ 2 + (p : K)) • v = 0 := by
    rw [add_smul, ← hcalc]; ext k; simp
  exact ⟨x, y, by linear_combination (smul_eq_zero.mp hzero).resolve_right hv_ne⟩

private lemma actsOnPlane_of_sum_two_sq {p : ℕ} {K : Type} [Field K]
    (h : ∃ x y : K, x ^ 2 + y ^ 2 = -(p : K)) : ActsOnPlane p K := by
  obtain ⟨x, y, hxy⟩ := h
  let φ : FrobeniusOrder p →+* Matrix (Fin 2) (Fin 2) K :=
    { toFun := fun q => Matrix.of fun r s => match r, s with
        | 0, 0 => (q.re : K) + q.imJ * x - q.imK * y
        | 0, 1 => -(q.imI : K) + q.imJ * y + q.imK * x
        | 1, 0 => (q.imI : K) + q.imJ * y + q.imK * x
        | 1, 1 => (q.re : K) - q.imJ * x + q.imK * y
      map_one' := by
        apply Matrix.ext; intro r s; fin_cases r <;> fin_cases s <;> simp
      map_zero' := by
        apply Matrix.ext; intro r s; fin_cases r <;> fin_cases s <;> simp
      map_add' := fun a b => by
        apply Matrix.ext; intro r s; fin_cases r <;> fin_cases s <;>
          simp [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
            QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add] <;> ring
      map_mul' := fun a b => by
        apply Matrix.ext; intro r s; fin_cases r <;> fin_cases s <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two,
            QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
            QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
        · linear_combination -((a.imJ : K) * b.imJ + (a.imK : K) * b.imK) * hxy
        · linear_combination -((a.imJ : K) * b.imK - (a.imK : K) * b.imJ) * hxy
        · linear_combination ((a.imJ : K) * b.imK - (a.imK : K) * b.imJ) * hxy
        · linear_combination -((a.imJ : K) * b.imJ + (a.imK : K) * b.imK) * hxy }
  exact ⟨(Matrix.toLinAlgEquiv' (n := Fin 2) (R := K)).toRingHom.comp φ⟩

private lemma not_isSquare_neg_one_zmod {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    ¬ IsSquare (-1 : ZMod p) := by
  rintro ⟨r, hr⟩
  have hne : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp ⟨r, by linear_combination hr⟩
  exact hne hp

private lemma exists_sq_eq_padic_odd {l : ℕ} [Fact l.Prime] (hl : l ≠ 2)
    (u : ℤ_[l]) (a0 : ZMod l) (ha0 : a0 ≠ 0) (heq : a0 ^ 2 = PadicInt.toZMod u) :
    ∃ z : ℤ_[l], z ^ 2 = u := by
  let F : Polynomial ℤ_[l] := Polynomial.X ^ 2 - Polynomial.C u
  let a : ℤ_[l] := (a0.val : ℤ_[l])
  have ha_mod : PadicInt.toZMod a = a0 := by simp [a]
  have ha_ne : PadicInt.toZMod a ≠ 0 := by rwa [ha_mod]
  have ha_norm : ‖a‖ = 1 :=
    norm_eq_one_of_not_dvd fun hdvd => ha_ne ((toZMod_eq_zero_iff_dvd a).mpr hdvd)
  have h2_norm : ‖(2 : ℤ_[l])‖ = 1 := norm_eq_one_of_not_dvd fun hdvd => by
    have h2z : ((2 : ℕ) : ZMod l) = 0 := by
      have h := (toZMod_eq_zero_iff_dvd (2 : ℤ_[l])).mpr hdvd
      rw [map_ofNat] at h; simpa using h
    have hle := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 l).mp h2z)
    have hge := (Fact.out : l.Prime).two_le
    omega
  have hder : ‖F.derivative.aeval a‖ = 1 := by
    have : F.derivative.aeval a = 2 * a := by simp [F]; left; norm_num
    rw [this, norm_mul, h2_norm, ha_norm, mul_one]
  have hf_lt : ‖F.aeval a‖ < 1 := by
    have hdvd : (l : ℤ_[l]) ∣ F.aeval a := by
      rw [← toZMod_eq_zero_iff_dvd]
      simp [F, ha_mod, heq]
    exact (PadicInt.norm_lt_one_iff_dvd _).mpr hdvd
  have hnorm : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 := by rw [hder]; simpa using hf_lt
  obtain ⟨z, hz, _⟩ := hensels_lemma hnorm
  exact ⟨z, by simp [F] at hz; exact sub_eq_zero.mp hz⟩

private lemma exists_sq_eq_padic_two (u : ℤ_[2]) (hu : (8 : ℤ_[2]) ∣ (1 - u)) :
    ∃ z : ℤ_[2], z ^ 2 = u := by
  let F : Polynomial ℤ_[2] := Polynomial.X ^ 2 - Polynomial.C u
  have hder : ‖F.derivative.aeval (1 : ℤ_[2])‖ = 2⁻¹ := by
    have : F.derivative.aeval (1 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) := by simp [F]; norm_num
    rw [this, PadicInt.norm_p]; norm_num
  have hf_le : ‖F.aeval (1 : ℤ_[2])‖ ≤ (8 : ℝ)⁻¹ := by
    obtain ⟨q, hq⟩ := hu
    have : F.aeval (1 : ℤ_[2]) = (2 : ℤ_[2]) ^ 3 * q := by
      simp [F]; rw [show (2 : ℤ_[2]) ^ 3 = 8 by norm_num]; exact hq
    rw [this, norm_mul, norm_pow, show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) by norm_num, PadicInt.norm_p]
    calc ((2 : ℝ)⁻¹) ^ 3 * ‖q‖ ≤ ((2 : ℝ)⁻¹) ^ 3 * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one q) (by positivity)
      _ = (8 : ℝ)⁻¹ := by norm_num
  have hnorm : ‖F.aeval (1 : ℤ_[2])‖ < ‖F.derivative.aeval (1 : ℤ_[2])‖ ^ 2 := by
    rw [hder]; exact lt_of_le_of_lt hf_le (by norm_num)
  obtain ⟨z, hz, _⟩ := hensels_lemma hnorm
  exact ⟨z, by simp [F] at hz; exact sub_eq_zero.mp hz⟩

theorem OMA.solution : type_of% @OMA.S_mo_68143.main := by
  intro p hpFact hp4
  have hp_prime : p.Prime := hpFact.out
  refine ⟨?_, ?_, ?_, ?_⟩
  -- 1. Not over ℚ
  · intro h
    obtain ⟨x, y, hxy⟩ := sum_two_sq_of_actsOnPlane
      (fun ⟨r, hr⟩ => by nlinarith [sq_nonneg r]) h
    have : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
    nlinarith [sq_nonneg x, sq_nonneg y]
  -- 2. Not over ℝ
  · intro h
    obtain ⟨x, y, hxy⟩ := sum_two_sq_of_actsOnPlane
      (fun ⟨r, hr⟩ => by nlinarith [sq_nonneg r]) h
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    nlinarith [sq_nonneg x, sq_nonneg y]
  -- 3. Not over ℚ_[p]
  · intro h
    have hnsq_p : ¬ IsSquare (-1 : ℚ_[p]) := by
      rintro ⟨r, hr⟩
      have hnr : ‖r‖ = 1 := by
        have hsq : ‖r‖ ^ 2 = 1 := by
          rw [← norm_pow, sq, ← hr, norm_neg, norm_one]
        nlinarith [norm_nonneg r]
      let rz : ℤ_[p] := ⟨r, hnr.le⟩
      have hrz : rz ^ 2 = -1 := by
        apply PadicInt.ext; change r ^ 2 = -1; rw [sq, ← hr]
      apply not_isSquare_neg_one_zmod hp4
      refine ⟨PadicInt.toZMod rz, ?_⟩
      have := congrArg PadicInt.toZMod hrz
      simpa [sq] using this.symm
    obtain ⟨x, y, hxy⟩ := sum_two_sq_of_actsOnPlane hnsq_p h
    have hnorm_p : ‖-(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := by rw [norm_neg, Padic.norm_p]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    by_cases hle : max ‖x‖ ‖y‖ ≤ 1
    · let xz : ℤ_[p] := ⟨x, le_trans (le_max_left _ _) hle⟩
      let yz : ℤ_[p] := ⟨y, le_trans (le_max_right _ _) hle⟩
      have hxyz : xz ^ 2 + yz ^ 2 = -(p : ℤ_[p]) := by
        apply PadicInt.ext; change x ^ 2 + y ^ 2 = -(p : ℚ_[p]); exact hxy
      have hmod := congrArg PadicInt.toZMod hxyz
      simp only [map_add, map_pow, map_neg, map_natCast, ZMod.natCast_self, neg_zero] at hmod
      have hx0 : PadicInt.toZMod xz = 0 := by
        by_contra hxn
        apply not_isSquare_neg_one_zmod hp4
        refine ⟨PadicInt.toZMod yz / PadicInt.toZMod xz, ?_⟩
        field_simp [hxn]
        linear_combination -hmod
      have hy0 : PadicInt.toZMod yz = 0 := by
        rw [hx0, zero_pow two_ne_zero, zero_add] at hmod
        exact eq_zero_of_pow_eq_zero hmod
      have hx_lt : ‖x‖ ≤ (p : ℝ)⁻¹ := by
        obtain ⟨q, hq⟩ := (toZMod_eq_zero_iff_dvd xz).mp hx0
        have hx' : x = (p : ℚ_[p]) * q := by simpa [xz] using congrArg Subtype.val hq
        rw [hx', norm_mul, Padic.norm_p]
        exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one q)
      have hy_lt : ‖y‖ ≤ (p : ℝ)⁻¹ := by
        obtain ⟨q, hq⟩ := (toZMod_eq_zero_iff_dvd yz).mp hy0
        have hy' : y = (p : ℚ_[p]) * q := by simpa [yz] using congrArg Subtype.val hq
        rw [hy', norm_mul, Padic.norm_p]
        exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one q)
      have hsum_le : ‖x ^ 2 + y ^ 2‖ ≤ ((p : ℝ)⁻¹) ^ 2 := by
        refine le_trans (Padic.nonarchimedean _ _) (max_le ?_ ?_)
        · rw [norm_pow]; nlinarith [norm_nonneg x, hx_lt]
        · rw [norm_pow]; nlinarith [norm_nonneg y, hy_lt]
      rw [hxy, hnorm_p] at hsum_le
      have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
      have hinv_pos : 0 < (p : ℝ)⁻¹ := inv_pos.mpr hp_pos
      have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt
      nlinarith
    · push Not at hle
      have hcase : ∀ a b : ℚ_[p], a ^ 2 + b ^ 2 = -(p : ℚ_[p]) → ‖b‖ ≤ ‖a‖ → 1 < ‖a‖ → False := by
        intro a b hab hba ha1
        have ha0 : a ≠ 0 := by intro h0; rw [h0, norm_zero] at ha1; linarith
        let rz : ℤ_[p] := ⟨b / a, by rw [norm_div]; exact div_le_one_of_le₀ hba (norm_nonneg a)⟩
        have hrhs_lt : ‖(-(p : ℚ_[p]) / a ^ 2 : ℚ_[p])‖ < 1 := by
          rw [norm_div, hnorm_p, norm_pow]
          have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp_prime.one_lt)
          have ha2 : 1 < ‖a‖ ^ 2 := by nlinarith
          exact (div_lt_one (by linarith)).mpr (lt_trans hinv_lt ha2)
        let tz : ℤ_[p] := ⟨-(p : ℚ_[p]) / a ^ 2, hrhs_lt.le⟩
        have heq : 1 + rz ^ 2 = tz := by
          apply PadicInt.ext
          change 1 + (b / a) ^ 2 = -(p : ℚ_[p]) / a ^ 2
          field_simp [ha0]; linear_combination hab
        have hmod : PadicInt.toZMod (1 + rz ^ 2) = 0 := by
          rw [heq, toZMod_eq_zero_iff_dvd]
          exact (PadicInt.norm_lt_one_iff_dvd _).mp hrhs_lt
        apply not_isSquare_neg_one_zmod hp4
        refine ⟨PadicInt.toZMod rz, ?_⟩
        simp only [map_add, map_one, map_pow] at hmod
        linear_combination -hmod
      rcases le_total ‖y‖ ‖x‖ with hxy' | hyx'
      · exact hcase x y hxy hxy' (by simpa [max_eq_left hxy'] using hle)
      · exact hcase y x (by rwa [add_comm]) hyx' (by simpa [max_eq_right hyx'] using hle)
  -- 4. Acts on ℚ_[l]² for every prime l ≠ p
  · intro l hlFact hne
    have hl_prime : l.Prime := hlFact.out
    apply actsOnPlane_of_sum_two_sq
    by_cases hl2 : l = 2
    · subst hl2
      rcases (show p % 8 = 3 ∨ p % 8 = 7 by omega) with h3 | h7
      · have hdvd : (8 : ℤ_[2]) ∣ (1 - (-(p : ℤ_[2]) - 4)) := by
          refine ⟨((p + 5) / 8 : ℕ), ?_⟩
          have : 8 * ((p + 5) / 8) = p + 5 := by omega
          have hcast : (8 : ℤ_[2]) * (((p + 5) / 8 : ℕ) : ℤ_[2]) = (p : ℤ_[2]) + 5 := by
            exact_mod_cast this
          linear_combination -hcast
        obtain ⟨z, hz⟩ := exists_sq_eq_padic_two (-(p : ℤ_[2]) - 4) hdvd
        refine ⟨(z : ℚ_[2]), 2, ?_⟩
        have hz' : (z : ℚ_[2]) ^ 2 = -(p : ℚ_[2]) - 4 := by
          have := congrArg (fun t : ℤ_[2] => (t : ℚ_[2])) hz
          push_cast at this; exact this
        linear_combination hz'
      · have hdvd : (8 : ℤ_[2]) ∣ (1 - (-(p : ℤ_[2]))) := by
          refine ⟨((p + 1) / 8 : ℕ), ?_⟩
          have : 8 * ((p + 1) / 8) = p + 1 := by omega
          have hcast : (8 : ℤ_[2]) * (((p + 1) / 8 : ℕ) : ℤ_[2]) = (p : ℤ_[2]) + 1 := by
            exact_mod_cast this
          linear_combination -hcast
        obtain ⟨z, hz⟩ := exists_sq_eq_padic_two (-(p : ℤ_[2])) hdvd
        refine ⟨(z : ℚ_[2]), 0, ?_⟩
        have hz' : (z : ℚ_[2]) ^ 2 = -(p : ℚ_[2]) := by
          have := congrArg (fun t : ℤ_[2] => (t : ℚ_[2])) hz
          simpa using this
        linear_combination hz'
    · have hsol : ∃ a0 b0 : ZMod l, a0 ^ 2 + b0 ^ 2 = -(p : ZMod l) := by
        let S1 : Finset (ZMod l) := Finset.univ.image fun a : ZMod l => a ^ 2
        let S2 : Finset (ZMod l) := Finset.univ.image fun b : ZMod l => -(p : ZMod l) - b ^ 2
        have hcard_sq : (l + 1) / 2 ≤ S1.card := by
          have hle : Fintype.card (ZMod l) ≤ 2 * S1.card - 1 := by
            have hfib : ∀ y ∈ S1, (Finset.univ.filter fun a : ZMod l => a ^ 2 = y).card ≤
                if y = 0 then 1 else 2 := fun y hy => by
              split_ifs with hy0
              · subst hy0
                calc (Finset.univ.filter fun a : ZMod l => a ^ 2 = 0).card
                    ≤ ({0} : Finset (ZMod l)).card := Finset.card_le_card fun a ha => by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at ha ⊢
                      exact eq_zero_of_pow_eq_zero ha
                  _ = 1 := Finset.card_singleton 0
              · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hy
                calc (Finset.univ.filter fun x : ZMod l => x ^ 2 = y).card
                    ≤ ({a, -a} : Finset (ZMod l)).card := Finset.card_le_card fun x hx => by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                        Finset.mem_singleton] at hx ⊢
                      rw [← ha] at hx
                      exact sq_eq_sq_iff_eq_or_eq_neg.mp hx
                  _ ≤ 2 := Finset.card_le_two
            have h0mem : (0 : ZMod l) ∈ S1 := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp⟩
            have hsum := Finset.card_eq_sum_card_fiberwise
              (f := fun a : ZMod l => a ^ 2) (s := Finset.univ) (t := S1)
              (fun a _ => Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
            have hbd : ∑ y ∈ S1, (Finset.univ.filter fun a : ZMod l => a ^ 2 = y).card ≤
                ∑ y ∈ S1, (if y = 0 then 1 else 2) := Finset.sum_le_sum hfib
            have hsum_if : ∑ y ∈ S1, (if y = 0 then (1 : ℕ) else 2) = 2 * S1.card - 1 := by
              rw [← Finset.add_sum_erase S1 _ h0mem]
              simp only [if_true]
              have hrest : ∑ x ∈ S1.erase 0, (if x = 0 then (1 : ℕ) else 2) = 2 * (S1.erase 0).card := by
                rw [Finset.sum_congr rfl fun x hx => if_neg (Finset.ne_of_mem_erase hx)]
                simp [mul_comm]
              rw [hrest, Finset.card_erase_of_mem h0mem]
              have : 1 ≤ S1.card := Finset.card_pos.mpr ⟨0, h0mem⟩
              omega
            rw [← hsum, Finset.card_univ, hsum_if] at hbd
            exact hbd
          rw [ZMod.card l] at hle; omega
        have hS2_card : S2.card = S1.card := by
          have : S2 = S1.image (fun t => -(p : ZMod l) - t) := by
            ext z; simp [S1, S2]
          rw [this, Finset.card_image_of_injective _ (fun a b hab => by linear_combination -hab)]
        have hne_inter : (S1 ∩ S2).Nonempty := by
          by_contra hemp
          have hdisj : Disjoint S1 S2 := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
          have hle := Finset.card_le_univ (S1 ∪ S2)
          rw [Finset.card_union_of_disjoint hdisj, hS2_card, ZMod.card l] at hle
          have hodd : l % 2 = 1 := (hl_prime.eq_two_or_odd).resolve_left hl2
          omega
        obtain ⟨z, hz⟩ := hne_inter
        obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
        obtain ⟨a0, _, rfl⟩ := Finset.mem_image.mp hz1
        obtain ⟨b0, _, hb0⟩ := Finset.mem_image.mp hz2
        exact ⟨a0, b0, by linear_combination -hb0⟩
      obtain ⟨a0, b0, hab0⟩ := hsol
      have hnp0 : -(p : ZMod l) ≠ 0 := by
        intro h0
        have : (p : ZMod l) = 0 := neg_eq_zero.mp h0
        have hdvd : l ∣ p := (ZMod.natCast_eq_zero_iff p l).mp this
        exact hne ((Nat.prime_dvd_prime_iff_eq hl_prime hp_prime).mp hdvd)
      have hlift : ∀ c0 d0 : ZMod l, c0 ^ 2 + d0 ^ 2 = -(p : ZMod l) → c0 ≠ 0 →
          ∃ x y : ℚ_[l], x ^ 2 + y ^ 2 = -(p : ℚ_[l]) := fun c0 d0 hcd hc0 => by
        let yz : ℤ_[l] := (d0.val : ℤ_[l])
        let u : ℤ_[l] := -(p : ℤ_[l]) - yz ^ 2
        have hu_mod : c0 ^ 2 = PadicInt.toZMod u := by
          simp [u, yz]; linear_combination hcd
        obtain ⟨xz, hxz⟩ := exists_sq_eq_padic_odd hl2 u c0 hc0 hu_mod
        refine ⟨(xz : ℚ_[l]), (yz : ℚ_[l]), ?_⟩
        have h' : (xz : ℚ_[l]) ^ 2 = -(p : ℚ_[l]) - (yz : ℚ_[l]) ^ 2 := by
          have := congrArg (fun t : ℤ_[l] => (t : ℚ_[l])) hxz
          simpa [u] using this
        linear_combination h'
      by_cases ha0 : a0 ≠ 0
      · exact hlift a0 b0 hab0 ha0
      · push Not at ha0
        have hb0 : b0 ≠ 0 := by
          intro hb; rw [ha0, hb] at hab0; simp at hab0; exact hnp0 (by rw [hab0]; simp)
        exact hlift b0 a0 (by rwa [add_comm]) hb0

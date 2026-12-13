import OMAStatements.S_mo_322457
import Mathlib.Algebra.CharP.Defs

open Polynomial

namespace OMA_Helpers_mo_322457

private lemma eval₂_add_sq_zero {K B : Type} [CommRing K] [CommRing B]
    (f : K →+* B) (x y : B) (hy : y ^ 2 = 0) (P : K[X]) :
    P.eval₂ f (x + y) = P.eval₂ f x + P.derivative.eval₂ f x * y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval₂_add, derivative_add, hp, hq]
    ring
  | monomial n a =>
    simp only [eval₂_monomial, derivative_monomial]
    cases n with
    | zero =>
      simp
    | succ m =>
      have hpow : (x + y) ^ (m + 1) = x ^ (m + 1) + ((m + 1 : ℕ) : B) * x ^ m * y := by
        induction m with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, ih]
          have hsq : y * y = 0 := by simpa [sq] using hy
          calc (x ^ (k + 1) + ((k + 1 : ℕ) : B) * x ^ k * y) * (x + y)
              = x ^ (k + 1) * x + (((k + 1 : ℕ) : B) * x ^ k * x + x ^ (k + 1)) * y +
                  ((k + 1 : ℕ) : B) * x ^ k * (y * y) := by ring
            _ = x ^ (k + 2) + ((k + 2 : ℕ) : B) * x ^ (k + 1) * y := by
                rw [hsq]
                push_cast
                ring
      rw [hpow, map_mul, map_natCast]
      simp only [Nat.add_sub_cancel]
      ring

private lemma dual_decomp {K : Type} [Field K] (c : DualNumber K) :
    c = algebraMap K (DualNumber K) c.fst +
      DualNumber.eps * algebraMap K (DualNumber K) c.snd := by
  apply TrivSqZeroExt.ext
  · change c.fst = c.fst + (0 * c.snd)
    ring
  · change c.snd = 0 + (0 * 0 + 1 * c.snd)
    ring

private lemma poly_decomp {K : Type} [Field K] (q : (DualNumber K)[X]) :
    ∃ q₁ : (DualNumber K)[X],
      q = (q.map (TrivSqZeroExt.fstHom K K K).toRingHom).map (algebraMap K (DualNumber K)) +
        C DualNumber.eps * q₁ := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    rcases hp with ⟨p₁, hp₁⟩
    rcases hr with ⟨r₁, hr₁⟩
    refine ⟨p₁ + r₁, ?_⟩
    simp only [Polynomial.map_add, mul_add]
    nth_rw 1 [hp₁, hr₁]
    ring
  | monomial n c =>
    refine ⟨C (algebraMap K (DualNumber K) c.snd) * X ^ n, ?_⟩
    have hmap : (monomial n c).map (TrivSqZeroExt.fstHom K K K).toRingHom =
        monomial n c.fst := Polynomial.map_monomial _
    rw [hmap, Polynomial.map_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
    rw [← mul_assoc, ← map_mul, ← add_mul, ← map_add, ← dual_decomp c]

private lemma reduceModEps_mk {K : Type} [Field K] (P : K[X]) (q : (DualNumber K)[X]) :
    OMA.S_mo_322457.reduceModEps P (AdjoinRoot.mk (P.map (algebraMap K (DualNumber K))) q) =
      AdjoinRoot.mk P (q.map (TrivSqZeroExt.fstHom K K K).toRingHom) := by
  change AdjoinRoot.lift _ _ _ (AdjoinRoot.mk _ q) = _
  rw [AdjoinRoot.lift_mk, ← eval₂_map]
  induction (q.map (TrivSqZeroExt.fstHom K K K).toRingHom) using Polynomial.induction_on' with
  | add p r hp hr => simp only [eval₂_add, map_add, hp, hr]
  | monomial n c =>
    simp only [← C_mul_X_pow_eq_monomial, eval₂_mul, eval₂_C, eval₂_X_pow, map_mul, map_pow,
      AdjoinRoot.mk_C, AdjoinRoot.mk_X]

private lemma sq_eq_zero_of_reduceModEps_eq_zero {K : Type} [Field K] (P : K[X])
    {z : AdjoinRoot (P.map (algebraMap K (DualNumber K)))}
    (hz : OMA.S_mo_322457.reduceModEps P z = 0) : z ^ 2 = 0 := by
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
  rw [reduceModEps_mk] at hz
  have hdvd : P ∣ q.map (TrivSqZeroExt.fstHom K K K).toRingHom := AdjoinRoot.mk_eq_zero.1 hz
  rcases hdvd with ⟨r, hr⟩
  rcases poly_decomp q with ⟨q₁, hq₁⟩
  have h0 : AdjoinRoot.mk (P.map (algebraMap K (DualNumber K)))
      ((q.map (TrivSqZeroExt.fstHom K K K).toRingHom).map (algebraMap K (DualNumber K))) = 0 := by
    rw [hr, Polynomial.map_mul, AdjoinRoot.mk_eq_zero]
    exact dvd_mul_right _ _
  have hz_eq : AdjoinRoot.mk (P.map (algebraMap K (DualNumber K))) q =
      AdjoinRoot.of (P.map (algebraMap K (DualNumber K))) DualNumber.eps *
        AdjoinRoot.mk (P.map (algebraMap K (DualNumber K))) q₁ := by
    conv_lhs => rw [hq₁]
    rw [map_add, h0, zero_add, map_mul]
    rfl
  rw [hz_eq, mul_pow, ← map_pow]
  have heps : (DualNumber.eps : DualNumber K) ^ 2 = 0 := by
    rw [sq, DualNumber.eps_mul_eps]
  rw [heps, map_zero, zero_mul]

end OMA_Helpers_mo_322457

theorem OMA.solution : type_of% @OMA.S_mo_322457.main := by
  refine ⟨?_, ?_⟩
  · intro K _ P hsep φ hred
    let P' := P.map (algebraMap K (DualNumber K))
    let r := AdjoinRoot.root P'
    let f : K →+* AdjoinRoot P' := (AdjoinRoot.of P').comp (algebraMap K (DualNumber K))
    let y : AdjoinRoot P' := φ r - r
    have hy0 : OMA.S_mo_322457.reduceModEps P y = 0 := by
      simp [y, hred]
    have hysq : y ^ 2 = 0 := OMA_Helpers_mo_322457.sq_eq_zero_of_reduceModEps_eq_zero P hy0
    have hP_r : P.eval₂ f r = 0 := by
      have h1 := AdjoinRoot.eval₂_root P'
      rw [eval₂_map] at h1
      exact h1
    have hP_φr : P.eval₂ f (φ r) = 0 := by
      have h1 : φ (P.eval₂ f r) = P.eval₂ (φ.toRingHom.comp f) (φ r) :=
        Polynomial.hom_eval₂ P f φ.toRingHom r
      have hcomp : φ.toRingHom.comp f = f := by
        ext c
        exact φ.commutes (algebraMap K (DualNumber K) c)
      rw [hcomp, hP_r, map_zero] at h1
      exact h1.symm
    have hmul0 : P.derivative.eval₂ f r * y = 0 := by
      have hadd := OMA_Helpers_mo_322457.eval₂_add_sq_zero f r y hysq P
      have hr_y : r + y = φ r := by simp [y]
      rw [hr_y, hP_φr, hP_r, zero_add] at hadd
      exact hadd.symm
    rcases hsep with ⟨u, v, huv⟩
    have huv_r : u.eval₂ f r * P.eval₂ f r + v.eval₂ f r * P.derivative.eval₂ f r = 1 := by
      have h := congrArg (Polynomial.eval₂ f r) huv
      simpa [eval₂_add, eval₂_mul, eval₂_one] using h
    rw [hP_r, mul_zero, zero_add] at huv_r
    have hy_zero : y = 0 := by
      calc y = 1 * y := (one_mul y).symm
        _ = (v.eval₂ f r * P.derivative.eval₂ f r) * y := by rw [huv_r]
        _ = v.eval₂ f r * (P.derivative.eval₂ f r * y) := mul_assoc _ _ _
        _ = 0 := by rw [hmul0, mul_zero]
    have hφr : φ r = r := sub_eq_zero.1 hy_zero
    apply AdjoinRoot.algHom_ext
    simpa [r] using hφr
  · intro K _ p hp hchar a Q
    let Q' := Q.map (algebraMap K (DualNumber K))
    let r := AdjoinRoot.root Q'
    let e : AdjoinRoot Q' := AdjoinRoot.of Q' DualNumber.eps
    let f : K →+* AdjoinRoot Q' := (AdjoinRoot.of Q').comp (algebraMap K (DualNumber K))
    have he2 : e ^ 2 = 0 := by
      change (AdjoinRoot.of Q' DualNumber.eps) ^ 2 = 0
      rw [← map_pow, sq, DualNumber.eps_mul_eps, map_zero]
    have hne2 : (-e) ^ 2 = 0 := by rw [neg_sq, he2]
    have hp0_B : (p : AdjoinRoot Q') = 0 := by
      have hpk : (p : K) = 0 := CharP.cast_eq_zero K p
      have h1 : f (p : K) = 0 := by rw [hpk, map_zero]
      rw [map_natCast] at h1
      exact h1
    have hQ_r : Q.eval₂ f r = 0 := by
      have h1 := AdjoinRoot.eval₂_root Q'
      rw [eval₂_map] at h1
      exact h1
    have hQderiv : Q.derivative.eval₂ f r = 0 := by
      have hd : Q.derivative = C (p : K) * X ^ (p - 1) := by
        simp [Q, derivative_X_pow]
      rw [hd, eval₂_mul, eval₂_C, map_natCast, hp0_B, zero_mul]
    have hplus : Q'.eval₂ (Algebra.ofId (DualNumber K) (AdjoinRoot Q')).toRingHom (r + e) = 0 := by
      change Q'.eval₂ (AdjoinRoot.of Q') (r + e) = 0
      rw [eval₂_map]
      change Q.eval₂ f (r + e) = 0
      rw [OMA_Helpers_mo_322457.eval₂_add_sq_zero f r e he2 Q, hQ_r, hQderiv, zero_mul, add_zero]
    have hminus : Q'.eval₂ (Algebra.ofId (DualNumber K) (AdjoinRoot Q')).toRingHom (r - e) = 0 := by
      change Q'.eval₂ (AdjoinRoot.of Q') (r - e) = 0
      rw [eval₂_map, sub_eq_add_neg]
      change Q.eval₂ f (r + -e) = 0
      rw [OMA_Helpers_mo_322457.eval₂_add_sq_zero f r (-e) hne2 Q, hQ_r, hQderiv, zero_mul, add_zero]
    let fwd : AdjoinRoot Q' →ₐ[DualNumber K] AdjoinRoot Q' :=
      AdjoinRoot.liftAlgHom Q' (Algebra.ofId (DualNumber K) (AdjoinRoot Q')) (r + e) hplus
    let inv : AdjoinRoot Q' →ₐ[DualNumber K] AdjoinRoot Q' :=
      AdjoinRoot.liftAlgHom Q' (Algebra.ofId (DualNumber K) (AdjoinRoot Q')) (r - e) hminus
    have hfwd_r : fwd r = r + e := AdjoinRoot.lift_root hplus
    have hinv_r : inv r = r - e := AdjoinRoot.lift_root hminus
    have hfwd_e : fwd e = e := fwd.commutes DualNumber.eps
    have hinv_e : inv e = e := inv.commutes DualNumber.eps
    have hfi : fwd.comp inv = AlgHom.id (DualNumber K) (AdjoinRoot Q') := by
      apply AdjoinRoot.algHom_ext
      change fwd (inv r) = r
      rw [hinv_r, map_sub, hfwd_r, hfwd_e]
      ring
    have hif : inv.comp fwd = AlgHom.id (DualNumber K) (AdjoinRoot Q') := by
      apply AdjoinRoot.algHom_ext
      change inv (fwd r) = r
      rw [hfwd_r, map_add, hinv_r, hinv_e]
      ring
    let ψ : AdjoinRoot Q' ≃ₐ[DualNumber K] AdjoinRoot Q' :=
      AlgEquiv.ofAlgHom fwd inv hfi hif
    refine ⟨ψ, ?_, ?_⟩
    · intro z
      have hhom : (OMA.S_mo_322457.reduceModEps Q).comp fwd.toRingHom =
          OMA.S_mo_322457.reduceModEps Q := by
        apply AdjoinRoot.ringHom_ext
        · refine RingHom.ext fun c => ?_
          change OMA.S_mo_322457.reduceModEps Q (fwd (AdjoinRoot.of Q' c)) =
            OMA.S_mo_322457.reduceModEps Q (AdjoinRoot.of Q' c)
          exact congrArg (OMA.S_mo_322457.reduceModEps Q) (fwd.commutes c)
        · change OMA.S_mo_322457.reduceModEps Q (fwd r) = OMA.S_mo_322457.reduceModEps Q r
          rw [hfwd_r, map_add]
          have he0 : OMA.S_mo_322457.reduceModEps Q e = 0 := by
            change AdjoinRoot.lift _ _ _ (AdjoinRoot.of Q' DualNumber.eps) = 0
            rw [AdjoinRoot.lift_of]
            change AdjoinRoot.of Q (0 : K) = 0
            exact map_zero _
          rw [he0, add_zero]
      exact RingHom.congr_fun hhom z
    · intro hrefl
      have hr_eq : ψ r = r := by rw [hrefl]; rfl
      have hfr : ψ r = r + e := hfwd_r
      rw [hfr] at hr_eq
      have he0 : e = 0 := by
        have := sub_eq_zero.2 hr_eq
        simpa using this
      have hne : (DualNumber.eps : DualNumber K) ≠ 0 := by
        intro h
        have h1 : (DualNumber.eps : DualNumber K).snd = (0 : DualNumber K).snd :=
          congrArg TrivSqZeroExt.snd h
        change (1 : K) = 0 at h1
        exact one_ne_zero h1
      have hdvd : Q' ∣ C (DualNumber.eps : DualNumber K) := AdjoinRoot.mk_eq_zero.1 he0
      have hmonQ : Q.Monic := Polynomial.monic_X_pow_sub_C a (Nat.ne_of_gt hp.out.pos)
      have hmonQ' : Q'.Monic := hmonQ.map (algebraMap K (DualNumber K))
      rcases hdvd with ⟨g, hg⟩
      have hg0 : g ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hg
        exact hne (C_eq_zero.1 hg)
      have hdeg := hmonQ'.natDegree_mul' hg0
      rw [← hg, natDegree_C] at hdeg
      have hdegQ' : Q'.natDegree = p := by
        rw [hmonQ.natDegree_map (algebraMap K (DualNumber K))]
        exact Polynomial.natDegree_X_pow_sub_C
      have hp2 : 2 ≤ p := hp.out.two_le
      omega

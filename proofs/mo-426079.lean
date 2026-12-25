import OMAStatements.S_mo_426079
import Mathlib

open OMA.S_mo_426079
open CategoryTheory CategoryTheory.Limits

universe u

section Helpers

variable {k : Type u} [Field k]

private noncomputable def nx (k : Type u) [Field k] : NodeRing k :=
  Ideal.Quotient.mk (nodeIdeal k) (MvPolynomial.X 0)

private noncomputable def ny (k : Type u) [Field k] : NodeRing k :=
  Ideal.Quotient.mk (nodeIdeal k) (MvPolynomial.X 1)

private lemma nx_mul_ny : nx k * ny k = 0 := by
  change Ideal.Quotient.mk (nodeIdeal k) (MvPolynomial.X 0 * MvPolynomial.X 1) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

private lemma ny_mul_nx : ny k * nx k = 0 := by
  rw [mul_comm, nx_mul_ny]

private noncomputable def evX (k : Type u) [Field k] : NodeRing k →+* Polynomial k :=
  Ideal.Quotient.lift (nodeIdeal k)
    (MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 => if i = 0 then Polynomial.X else 0))
    (fun p hp => by rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩; simp)

private noncomputable def evY (k : Type u) [Field k] : NodeRing k →+* Polynomial k :=
  Ideal.Quotient.lift (nodeIdeal k)
    (MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 => if i = 1 then Polynomial.X else 0))
    (fun p hp => by rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩; simp)

private lemma evX_nx : evX k (nx k) = Polynomial.X := by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = _
  simp

private lemma evX_ny : evX k (ny k) = 0 := by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = _
  simp

private lemma evY_nx : evY k (nx k) = 0 := by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0) = _
  simp

private lemma evY_ny : evY k (ny k) = Polynomial.X := by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1) = _
  simp

private lemma node_decomp (r : NodeRing k) :
    ∃ (c : k) (p q : Polynomial k),
      r = Ideal.Quotient.mk (nodeIdeal k) (MvPolynomial.C c) +
          nx k * Polynomial.aeval (nx k) p +
          ny k * Polynomial.aeval (ny k) q := by
  refine Quotient.inductionOn' r fun f => ?_
  induction f using MvPolynomial.induction_on with
  | C c =>
    exact ⟨c, 0, 0, by simp; rfl⟩
  | add f₁ f₂ h₁ h₂ =>
    rcases h₁ with ⟨c₁, p₁, q₁, e₁⟩
    rcases h₂ with ⟨c₂, p₂, q₂, e₂⟩
    refine ⟨c₁ + c₂, p₁ + p₂, q₁ + q₂, ?_⟩
    change Ideal.Quotient.mk (nodeIdeal k) (f₁ + f₂) = _
    rw [map_add]
    have e₁' : Ideal.Quotient.mk (nodeIdeal k) f₁ = _ := e₁
    have e₂' : Ideal.Quotient.mk (nodeIdeal k) f₂ = _ := e₂
    rw [e₁', e₂']
    simp only [map_add]
    ring
  | mul_X f₁ i h₁ =>
    rcases h₁ with ⟨c₁, p₁, q₁, e₁⟩
    fin_cases i
    · refine ⟨0, Polynomial.C c₁ + Polynomial.X * p₁, 0, ?_⟩
      change Ideal.Quotient.mk (nodeIdeal k) (f₁ * MvPolynomial.X 0) = _
      rw [map_mul]
      change Ideal.Quotient.mk (nodeIdeal k) f₁ * nx k = _
      have e₁' : Ideal.Quotient.mk (nodeIdeal k) f₁ = _ := e₁
      rw [e₁']
      simp only [map_zero, mul_zero, add_zero, zero_add, map_add, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_X]
      have hC : algebraMap k (NodeRing k) c₁ = Ideal.Quotient.mk (nodeIdeal k) (MvPolynomial.C c₁) := rfl
      rw [hC]
      have hyx : ny k * Polynomial.aeval (ny k) q₁ * nx k = 0 := by
        calc ny k * Polynomial.aeval (ny k) q₁ * nx k
            = (nx k * ny k) * Polynomial.aeval (ny k) q₁ := by ring
          _ = 0 := by rw [nx_mul_ny, zero_mul]
      have hrew : (Ideal.Quotient.mk (nodeIdeal k) (MvPolynomial.C c₁) + nx k * Polynomial.aeval (nx k) p₁ + ny k * Polynomial.aeval (ny k) q₁) * nx k = Ideal.Quotient.mk (nodeIdeal k) (MvPolynomial.C c₁) * nx k + nx k ^ 2 * Polynomial.aeval (nx k) p₁ + ny k * Polynomial.aeval (ny k) q₁ * nx k := by ring
      rw [hrew]
      calc Ideal.Quotient.mk (nodeIdeal k) (MvPolynomial.C c₁) * nx k +
           nx k ^ 2 * Polynomial.aeval (nx k) p₁ +
           ny k * Polynomial.aeval (ny k) q₁ * nx k
          = Ideal.Quotient.mk (nodeIdeal k) (MvPolynomial.C c₁) * nx k +
            nx k ^ 2 * Polynomial.aeval (nx k) p₁ + 0 := by rw [hyx]
        _ = _ := by ring
    · refine ⟨0, 0, Polynomial.C c₁ + Polynomial.X * q₁, ?_⟩
      change Ideal.Quotient.mk (nodeIdeal k) (f₁ * MvPolynomial.X 1) = _
      rw [map_mul]
      change Ideal.Quotient.mk (nodeIdeal k) f₁ * ny k = _
      have e₁' : Ideal.Quotient.mk (nodeIdeal k) f₁ = _ := e₁
      rw [e₁']
      simp only [map_zero, mul_zero, add_zero, zero_add, map_add, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_X]
      have hC : algebraMap k (NodeRing k) c₁ = Ideal.Quotient.mk (nodeIdeal k) (MvPolynomial.C c₁) := rfl
      rw [hC]
      have hxy : nx k * Polynomial.aeval (nx k) p₁ * ny k = 0 := by
        calc nx k * Polynomial.aeval (nx k) p₁ * ny k
            = (nx k * ny k) * Polynomial.aeval (nx k) p₁ := by ring
          _ = 0 := by rw [nx_mul_ny, zero_mul]
      have hrew : (Ideal.Quotient.mk (nodeIdeal k) (MvPolynomial.C c₁) + nx k * Polynomial.aeval (nx k) p₁ + ny k * Polynomial.aeval (ny k) q₁) * ny k = Ideal.Quotient.mk (nodeIdeal k) (MvPolynomial.C c₁) * ny k + nx k * Polynomial.aeval (nx k) p₁ * ny k + ny k ^ 2 * Polynomial.aeval (ny k) q₁ := by ring
      rw [hrew]
      calc Ideal.Quotient.mk (nodeIdeal k) (MvPolynomial.C c₁) * ny k +
           nx k * Polynomial.aeval (nx k) p₁ * ny k +
           ny k ^ 2 * Polynomial.aeval (ny k) q₁
          = Ideal.Quotient.mk (nodeIdeal k) (MvPolynomial.C c₁) * ny k + 0 +
            ny k ^ 2 * Polynomial.aeval (ny k) q₁ := by rw [hxy]
        _ = _ := by ring

private lemma evX_aeval_nx (p : Polynomial k) :
    evX k (Polynomial.aeval (nx k) p) = p := by
  induction p using Polynomial.induction_on with
  | C c =>
    rw [Polynomial.aeval_C]
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C c) = Polynomial.C c
    simp
  | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | monomial n c _ =>
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [map_mul, map_pow, evX_nx]
    have hC : evX k (algebraMap k (NodeRing k) c) = Polynomial.C c := by
      change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C c) = Polynomial.C c; simp
    rw [hC]

private lemma evX_aeval_ny (q : Polynomial k) :
    evX k (Polynomial.aeval (ny k) q) = Polynomial.C (q.eval 0) := by
  induction q using Polynomial.induction_on with
  | C c =>
    rw [Polynomial.aeval_C]
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C c) = Polynomial.C (Polynomial.eval 0 (Polynomial.C c))
    simp
  | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | monomial n c _ =>
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [map_mul, map_pow, evX_ny]
    have hC : evX k (algebraMap k (NodeRing k) c) = Polynomial.C c := by
      change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C c) = Polynomial.C c; simp
    rw [hC, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    cases n with
    | zero => simp
    | succ n => simp

private lemma evY_aeval_ny (q : Polynomial k) :
    evY k (Polynomial.aeval (ny k) q) = q := by
  induction q using Polynomial.induction_on with
  | C c =>
    rw [Polynomial.aeval_C]
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C c) = Polynomial.C c
    simp
  | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | monomial n c _ =>
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [map_mul, map_pow, evY_ny]
    have hC : evY k (algebraMap k (NodeRing k) c) = Polynomial.C c := by
      change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C c) = Polynomial.C c; simp
    rw [hC]

private lemma evY_aeval_nx (p : Polynomial k) :
    evY k (Polynomial.aeval (nx k) p) = Polynomial.C (p.eval 0) := by
  induction p using Polynomial.induction_on with
  | C c =>
    rw [Polynomial.aeval_C]
    change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C c) = Polynomial.C (Polynomial.eval 0 (Polynomial.C c))
    simp
  | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | monomial n c _ =>
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [map_mul, map_pow, evY_nx]
    have hC : evY k (algebraMap k (NodeRing k) c) = Polynomial.C c := by
      change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C c) = Polynomial.C c; simp
    rw [hC, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    cases n with
    | zero => simp
    | succ n => simp

private lemma evX_C (c : k) :
    evX k (Ideal.Quotient.mk (nodeIdeal k) (MvPolynomial.C c)) = Polynomial.C c := by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C c) = Polynomial.C c; simp

private lemma evY_C (c : k) :
    evY k (Ideal.Quotient.mk (nodeIdeal k) (MvPolynomial.C c)) = Polynomial.C c := by
  change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C c) = Polynomial.C c; simp

private lemma eq_zero_of_evX_evY {r : NodeRing k} (hx : evX k r = 0) (hy : evY k r = 0) :
    r = 0 := by
  rcases node_decomp r with ⟨c, p, q, rfl⟩
  rw [map_add, map_add, map_mul, map_mul, evX_C, evX_nx, evX_ny, evX_aeval_nx, zero_mul, add_zero] at hx
  rw [map_add, map_add, map_mul, map_mul, evY_C, evY_nx, evY_ny, evY_aeval_ny, zero_mul, add_zero] at hy
  have hc : c = 0 := by
    have := congr_arg (Polynomial.eval 0) hx
    simp at this
    exact this
  rw [hc, map_zero, zero_add] at hx hy
  have hp : p = 0 := by
    have := mul_eq_zero.mp hx
    exact this.resolve_left Polynomial.X_ne_zero
  have hq : q = 0 := by
    have := mul_eq_zero.mp hy
    exact this.resolve_left Polynomial.X_ne_zero
  simp [hc, hp, hq]

private lemma nodeRing_isReduced (k : Type u) [Field k] : IsReduced (NodeRing k) := by
  refine ⟨fun r ⟨n, hn⟩ => ?_⟩
  have hX : evX k r = 0 := eq_zero_of_pow_eq_zero (by rw [← map_pow, hn, map_zero])
  have hY : evY k r = 0 := eq_zero_of_pow_eq_zero (by rw [← map_pow, hn, map_zero])
  exact eq_zero_of_evX_evY hX hY

private lemma nodeLocal_isReduced (k : Type u) [Field k] : IsReduced (NodeLocal k) := by
  haveI := nodeRing_isReduced k
  refine ⟨fun z ⟨n, hn⟩ => ?_⟩
  induction z using Localization.induction_on with
  | H p =>
    rcases p with ⟨r, s⟩
    change (Localization.mk r s) ^ n = 0 at hn
    rw [Localization.mk_pow] at hn
    have h0 : Localization.mk (r ^ n) (s ^ n) = Localization.mk 0 1 := by
      rwa [Localization.mk_zero 1]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h0
    rcases h0 with ⟨t, ht⟩
    simp only [mul_zero, one_mul] at ht
    have hn_pos : 0 < n := by
      by_contra h0n
      have hn0 : n = 0 := by omega
      subst hn0
      simp only [pow_zero, mul_one, OneMemClass.coe_one] at ht
      exact (t.2 (by change nodeEval0 k (t : NodeRing k) = 0; rw [ht, map_zero])).elim
    have htr : ((t : NodeRing k) * r) ^ n = 0 := by
      rw [mul_pow]
      calc (t : NodeRing k) ^ n * r ^ n
          = (t : NodeRing k) ^ (n - 1) * ((t : NodeRing k) * r ^ n) := by
            rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn_pos]
        _ = 0 := by rw [show (t : NodeRing k) * r ^ n = 0 by simpa using ht, mul_zero]
    have ht0 : (t : NodeRing k) * r = 0 := eq_zero_of_pow_eq_zero htr
    have hres : Localization.mk r s = Localization.mk 0 1 := by
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨t, by simp [ht0]⟩
    simpa [Localization.mk_zero] using hres

private lemma nodeLocal_isNoetherian (k : Type u) [Field k] : IsNoetherianRing (NodeLocal k) := by
  haveI : IsNoetherianRing (MvPolynomial (Fin 2) k) := inferInstance
  haveI : IsNoetherianRing (NodeRing k) := Ideal.Quotient.isNoetherianRing _
  exact IsLocalization.isNoetherianRing (nodeMaximal k).primeCompl (NodeLocal k) inferInstance

private lemma nx_mul_eq_zero_iff (r : NodeRing k) :
    nx k * r = 0 ↔ ∃ s : NodeRing k, r = ny k * s := by
  constructor
  · intro h
    have hx : evX k r = 0 := by
      have : Polynomial.X * evX k r = 0 := by simpa [map_mul, evX_nx] using congr_arg (evX k) h
      exact (mul_eq_zero.mp this).resolve_left Polynomial.X_ne_zero
    rcases node_decomp r with ⟨c, p, q, rfl⟩
    rw [map_add, map_add, map_mul, map_mul, evX_C, evX_nx, evX_ny, evX_aeval_nx, zero_mul, add_zero] at hx
    have hc : c = 0 := by
      have := congr_arg (Polynomial.eval 0) hx
      simpa using this
    rw [hc, map_zero, zero_add] at hx
    have hp : p = 0 := (mul_eq_zero.mp hx).resolve_left Polynomial.X_ne_zero
    refine ⟨Polynomial.aeval (ny k) q, ?_⟩
    simp [hc, hp]
  · rintro ⟨s, rfl⟩
    rw [← mul_assoc, nx_mul_ny, zero_mul]

private lemma ny_mul_eq_zero_iff (r : NodeRing k) :
    ny k * r = 0 ↔ ∃ s : NodeRing k, r = nx k * s := by
  constructor
  · intro h
    have hy : evY k r = 0 := by
      have : Polynomial.X * evY k r = 0 := by simpa [map_mul, evY_ny] using congr_arg (evY k) h
      exact (mul_eq_zero.mp this).resolve_left Polynomial.X_ne_zero
    rcases node_decomp r with ⟨c, p, q, rfl⟩
    rw [map_add, map_add, map_mul, map_mul, evY_C, evY_nx, evY_ny, evY_aeval_ny, zero_mul, add_zero] at hy
    have hc : c = 0 := by
      have := congr_arg (Polynomial.eval 0) hy
      simpa using this
    rw [hc, map_zero, zero_add] at hy
    have hq : q = 0 := (mul_eq_zero.mp hy).resolve_left Polynomial.X_ne_zero
    refine ⟨Polynomial.aeval (nx k) p, ?_⟩
    simp [hc, hq]
  · rintro ⟨s, rfl⟩
    rw [← mul_assoc, ny_mul_nx, zero_mul]

private lemma nodeEval0_eq_zero_iff (r : NodeRing k) :
    nodeEval0 k r = 0 ↔ ∃ a b : NodeRing k, r = nx k * a + ny k * b := by
  constructor
  · intro hr
    rcases node_decomp r with ⟨c, p, q, rfl⟩
    have hc : c = 0 := by
      have h0 : nodeEval0 k (nx k) = 0 := by change MvPolynomial.eval 0 (MvPolynomial.X 0) = 0; simp
      have h1 : nodeEval0 k (ny k) = 0 := by change MvPolynomial.eval 0 (MvPolynomial.X 1) = 0; simp
      have hC : nodeEval0 k (Ideal.Quotient.mk (nodeIdeal k) (MvPolynomial.C c)) = c := by
        change MvPolynomial.eval 0 (MvPolynomial.C c) = c; simp
      simpa [map_add, map_mul, h0, h1, hC] using hr
    refine ⟨Polynomial.aeval (nx k) p, Polynomial.aeval (ny k) q, ?_⟩
    simp [hc]
  · rintro ⟨a, b, rfl⟩
    have h0 : nodeEval0 k (nx k) = 0 := by change MvPolynomial.eval 0 (MvPolynomial.X 0) = 0; simp
    have h1 : nodeEval0 k (ny k) = 0 := by change MvPolynomial.eval 0 (MvPolynomial.X 1) = 0; simp
    simp [map_add, map_mul, h0, h1]

private noncomputable def lx (k : Type u) [Field k] : NodeLocal k :=
  algebraMap (NodeRing k) (NodeLocal k) (nx k)

private noncomputable def ly (k : Type u) [Field k] : NodeLocal k :=
  algebraMap (NodeRing k) (NodeLocal k) (ny k)

private lemma lx_mul_ly : lx k * ly k = 0 := by
  rw [lx, ly, ← map_mul, nx_mul_ny, map_zero]

private lemma ly_mul_lx : ly k * lx k = 0 := by
  rw [mul_comm, lx_mul_ly]

private lemma lx_mem_max : lx k ∈ IsLocalRing.maximalIdeal (NodeLocal k) := by
  have hm : nx k ∈ nodeMaximal k := by
    change nodeEval0 k (nx k) = 0
    change MvPolynomial.eval 0 (MvPolynomial.X 0) = 0; simp
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (nodeMaximal k) (NodeLocal k)]
  exact Ideal.mem_map_of_mem _ hm

private lemma ly_mem_max : ly k ∈ IsLocalRing.maximalIdeal (NodeLocal k) := by
  have hm : ny k ∈ nodeMaximal k := by
    change nodeEval0 k (ny k) = 0
    change MvPolynomial.eval 0 (MvPolynomial.X 1) = 0; simp
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (nodeMaximal k) (NodeLocal k)]
  exact Ideal.mem_map_of_mem _ hm

private lemma lx_mul_eq_zero_iff (z : NodeLocal k) :
    lx k * z = 0 ↔ ∃ w : NodeLocal k, z = ly k * w := by
  constructor
  · intro h
    induction z using Localization.induction_on with
    | H p =>
      rcases p with ⟨r, s⟩
      have h0 : Localization.mk (nx k * r) s = Localization.mk 0 1 := by
        have h' : Localization.mk (nx k) 1 * Localization.mk r s = Localization.mk 0 1 := by
          change lx k * Localization.mk r s = Localization.mk 0 1
          rwa [Localization.mk_zero 1]
        rw [Localization.mk_mul, one_mul] at h'
        exact h'
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h0
      rcases h0 with ⟨t, ht⟩
      simp only [mul_zero, OneMemClass.coe_one, one_mul] at ht
      have htr : nx k * ((t : NodeRing k) * r) = 0 := by
        calc nx k * ((t : NodeRing k) * r) = (t : NodeRing k) * (nx k * r) := by ring
          _ = 0 := ht
      rcases (nx_mul_eq_zero_iff _).mp htr with ⟨u, hu⟩
      refine ⟨Localization.mk u (t * s), ?_⟩
      change Localization.mk r s = Localization.mk (ny k) 1 * Localization.mk u (t * s)
      rw [Localization.mk_mul, one_mul]
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
      calc (t : NodeRing k) * (s : NodeRing k) * r = (s : NodeRing k) * ((t : NodeRing k) * r) := by ring
        _ = (s : NodeRing k) * (ny k * u) := by rw [hu]
  · rintro ⟨w, rfl⟩
    rw [← mul_assoc, lx_mul_ly, zero_mul]

private lemma ly_mul_eq_zero_iff (z : NodeLocal k) :
    ly k * z = 0 ↔ ∃ w : NodeLocal k, z = lx k * w := by
  constructor
  · intro h
    induction z using Localization.induction_on with
    | H p =>
      rcases p with ⟨r, s⟩
      have h0 : Localization.mk (ny k * r) s = Localization.mk 0 1 := by
        have h' : Localization.mk (ny k) 1 * Localization.mk r s = Localization.mk 0 1 := by
          change ly k * Localization.mk r s = Localization.mk 0 1
          rwa [Localization.mk_zero 1]
        rw [Localization.mk_mul, one_mul] at h'
        exact h'
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h0
      rcases h0 with ⟨t, ht⟩
      simp only [mul_zero, OneMemClass.coe_one, one_mul] at ht
      have htr : ny k * ((t : NodeRing k) * r) = 0 := by
        calc ny k * ((t : NodeRing k) * r) = (t : NodeRing k) * (ny k * r) := by ring
          _ = 0 := ht
      rcases (ny_mul_eq_zero_iff _).mp htr with ⟨u, hu⟩
      refine ⟨Localization.mk u (t * s), ?_⟩
      change Localization.mk r s = Localization.mk (nx k) 1 * Localization.mk u (t * s)
      rw [Localization.mk_mul, one_mul]
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
      calc (t : NodeRing k) * (s : NodeRing k) * r = (s : NodeRing k) * ((t : NodeRing k) * r) := by ring
        _ = (s : NodeRing k) * (nx k * u) := by rw [hu]
  · rintro ⟨w, rfl⟩
    rw [← mul_assoc, ly_mul_lx, zero_mul]

private lemma mem_max_eq_add {z : NodeLocal k} (hz : z ∈ IsLocalRing.maximalIdeal (NodeLocal k)) :
    ∃ a b : NodeLocal k, z = lx k * a + ly k * b := by
  induction z using Localization.induction_on with
  | H p =>
    rcases p with ⟨r, s⟩
    have hr : r ∈ nodeMaximal k := by
      have hrm : Localization.mk r s ∈ IsLocalRing.maximalIdeal (NodeLocal k) := hz
      have h1 : algebraMap (NodeRing k) (NodeLocal k) r ∈ IsLocalRing.maximalIdeal (NodeLocal k) := by
        have := Ideal.mul_mem_left _ (algebraMap (NodeRing k) (NodeLocal k) (s : NodeRing k)) hrm
        have hmul : algebraMap (NodeRing k) (NodeLocal k) (s : NodeRing k) * Localization.mk r s =
            algebraMap (NodeRing k) (NodeLocal k) r := by
          change Localization.mk (s : NodeRing k) 1 * Localization.mk r s = Localization.mk r 1
          rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          exact ⟨1, by simp [mul_comm]⟩
        rwa [hmul] at this
      by_contra hnot
      have hunit : IsUnit (algebraMap (NodeRing k) (NodeLocal k) r) :=
        IsLocalization.map_units (NodeLocal k) (⟨r, hnot⟩ : (nodeMaximal k).primeCompl)
      exact (IsLocalRing.notMem_maximalIdeal.mpr hunit) h1
    rcases (nodeEval0_eq_zero_iff r).mp hr with ⟨a, b, hab⟩
    refine ⟨Localization.mk a s, Localization.mk b s, ?_⟩
    change Localization.mk r s =
        Localization.mk (nx k) 1 * Localization.mk a s + Localization.mk (ny k) 1 * Localization.mk b s
    rw [Localization.mk_mul, Localization.mk_mul, Localization.add_mk_self]
    simp only [one_mul, ← hab]

private lemma mem_max_of_lx_sq_mul_eq_zero {z : NodeLocal k} (h : lx k * (lx k * z) = 0) :
    z ∈ IsLocalRing.maximalIdeal (NodeLocal k) := by
  induction z using Localization.induction_on with
  | H p =>
    rcases p with ⟨r, s⟩
    have h0 : Localization.mk (nx k * (nx k * r)) s = Localization.mk 0 1 := by
      have h' : Localization.mk (nx k) 1 * (Localization.mk (nx k) 1 * Localization.mk r s) = Localization.mk 0 1 := by
        change lx k * (lx k * Localization.mk r s) = Localization.mk 0 1
        rwa [Localization.mk_zero 1]
      rw [Localization.mk_mul, one_mul, Localization.mk_mul, one_mul] at h'
      exact h'
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h0
    rcases h0 with ⟨t, ht⟩
    simp only [mul_zero, OneMemClass.coe_one, one_mul] at ht
    have hx : evX k ((t : NodeRing k) * r) = 0 := by
      have h1 : nx k * (nx k * ((t : NodeRing k) * r)) = 0 := by
        calc nx k * (nx k * ((t : NodeRing k) * r))
            = (t : NodeRing k) * (nx k * (nx k * r)) := by ring
          _ = 0 := ht
      have h2 : Polynomial.X * (Polynomial.X * evX k ((t : NodeRing k) * r)) = 0 := by
        simpa [map_mul, evX_nx] using congr_arg (evX k) h1
      have h3 := (mul_eq_zero.mp h2).resolve_left Polynomial.X_ne_zero
      exact (mul_eq_zero.mp h3).resolve_left Polynomial.X_ne_zero
    have htr_eq : nx k * ((t : NodeRing k) * r) = 0 := by
      apply eq_zero_of_evX_evY
      · simp [map_mul, evX_nx, hx]
      · simp [map_mul, evY_nx]
    rcases (nx_mul_eq_zero_iff ((t : NodeRing k) * r)).mp htr_eq with ⟨u, hu⟩
    have hr_mem : r ∈ nodeMaximal k := by
      have ht_eval : nodeEval0 k (t : NodeRing k) ≠ 0 := t.2
      have htr_eval : nodeEval0 k ((t : NodeRing k) * r) = 0 := by
        rw [hu]
        exact (nodeEval0_eq_zero_iff _).mpr ⟨0, u, by simp⟩
      rw [map_mul] at htr_eval
      exact (mul_eq_zero.mp htr_eval).resolve_left ht_eval
    have hrm_loc : algebraMap (NodeRing k) (NodeLocal k) r ∈ IsLocalRing.maximalIdeal (NodeLocal k) := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (nodeMaximal k) (NodeLocal k)]
      exact Ideal.mem_map_of_mem _ hr_mem
    have := Ideal.mul_mem_left _ (Localization.mk 1 s) hrm_loc
    have hmk : Localization.mk 1 s * algebraMap (NodeRing k) (NodeLocal k) r = Localization.mk r s := by
      change Localization.mk 1 s * Localization.mk r 1 = Localization.mk r s
      rw [Localization.mk_mul, one_mul, mul_one]
    rwa [hmk] at this

private lemma mem_max_of_ly_sq_mul_eq_zero {z : NodeLocal k} (h : ly k * (ly k * z) = 0) :
    z ∈ IsLocalRing.maximalIdeal (NodeLocal k) := by
  induction z using Localization.induction_on with
  | H p =>
    rcases p with ⟨r, s⟩
    have h0 : Localization.mk (ny k * (ny k * r)) s = Localization.mk 0 1 := by
      have h' : Localization.mk (ny k) 1 * (Localization.mk (ny k) 1 * Localization.mk r s) = Localization.mk 0 1 := by
        change ly k * (ly k * Localization.mk r s) = Localization.mk 0 1
        rwa [Localization.mk_zero 1]
      rw [Localization.mk_mul, one_mul, Localization.mk_mul, one_mul] at h'
      exact h'
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h0
    rcases h0 with ⟨t, ht⟩
    simp only [mul_zero, OneMemClass.coe_one, one_mul] at ht
    have hy : evY k ((t : NodeRing k) * r) = 0 := by
      have h1 : ny k * (ny k * ((t : NodeRing k) * r)) = 0 := by
        calc ny k * (ny k * ((t : NodeRing k) * r))
            = (t : NodeRing k) * (ny k * (ny k * r)) := by ring
          _ = 0 := ht
      have h2 : Polynomial.X * (Polynomial.X * evY k ((t : NodeRing k) * r)) = 0 := by
        simpa [map_mul, evY_ny] using congr_arg (evY k) h1
      have h3 := (mul_eq_zero.mp h2).resolve_left Polynomial.X_ne_zero
      exact (mul_eq_zero.mp h3).resolve_left Polynomial.X_ne_zero
    have htr_eq : ny k * ((t : NodeRing k) * r) = 0 := by
      apply eq_zero_of_evX_evY
      · simp [map_mul, evX_ny]
      · simp [map_mul, evY_ny, hy]
    rcases (ny_mul_eq_zero_iff ((t : NodeRing k) * r)).mp htr_eq with ⟨u, hu⟩
    have hr_mem : r ∈ nodeMaximal k := by
      have ht_eval : nodeEval0 k (t : NodeRing k) ≠ 0 := t.2
      have htr_eval : nodeEval0 k ((t : NodeRing k) * r) = 0 := by
        rw [hu]
        exact (nodeEval0_eq_zero_iff _).mpr ⟨u, 0, by simp⟩
      rw [map_mul] at htr_eval
      exact (mul_eq_zero.mp htr_eval).resolve_left ht_eval
    have hrm_loc : algebraMap (NodeRing k) (NodeLocal k) r ∈ IsLocalRing.maximalIdeal (NodeLocal k) := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (nodeMaximal k) (NodeLocal k)]
      exact Ideal.mem_map_of_mem _ hr_mem
    have := Ideal.mul_mem_left _ (Localization.mk 1 s) hrm_loc
    have hmk : Localization.mk 1 s * algebraMap (NodeRing k) (NodeLocal k) r = Localization.mk r s := by
      change Localization.mk 1 s * Localization.mk r 1 = Localization.mk r s
      rw [Localization.mk_mul, one_mul, mul_one]
    rwa [hmk] at this

private lemma nodeLocal_max_not_principal (k : Type u) [Field k] :
    ¬ (IsLocalRing.maximalIdeal (NodeLocal k)).IsPrincipal := by
  intro ⟨⟨f, hf⟩⟩
  have hxm : lx k ∈ Ideal.span {f} := by
    have hm : lx k ∈ (IsLocalRing.maximalIdeal (NodeLocal k) : Set (NodeLocal k)) := lx_mem_max
    rw [hf] at hm; exact hm
  have hym : ly k ∈ Ideal.span {f} := by
    have hm : ly k ∈ (IsLocalRing.maximalIdeal (NodeLocal k) : Set (NodeLocal k)) := ly_mem_max
    rw [hf] at hm; exact hm
  rcases Ideal.mem_span_singleton.mp hxm with ⟨u, hu⟩
  rcases Ideal.mem_span_singleton.mp hym with ⟨v, hv⟩
  have hf_mem : f ∈ IsLocalRing.maximalIdeal (NodeLocal k) := by
    rw [hf]; exact Ideal.subset_span (Set.mem_singleton f)
  rcases mem_max_eq_add hf_mem with ⟨a, b, hab⟩
  have h1 : lx k = lx k * (a * u) + ly k * (b * u) := by
    calc lx k = f * u := hu
      _ = (lx k * a + ly k * b) * u := by rw [hab]
      _ = lx k * (a * u) + ly k * (b * u) := by ring
  have h2 : ly k = lx k * (a * v) + ly k * (b * v) := by
    calc ly k = f * v := hv
      _ = (lx k * a + ly k * b) * v := by rw [hab]
      _ = lx k * (a * v) + ly k * (b * v) := by ring
  have hu_mul : lx k * (1 - a * u) = ly k * (b * u) := by
    calc lx k * (1 - a * u) = lx k - lx k * (a * u) := by ring
      _ = (lx k * (a * u) + ly k * (b * u)) - lx k * (a * u) := by rw [← h1]
      _ = ly k * (b * u) := by ring
  have hv_mul : ly k * (1 - b * v) = lx k * (a * v) := by
    calc ly k * (1 - b * v) = ly k - ly k * (b * v) := by ring
      _ = (lx k * (a * v) + ly k * (b * v)) - ly k * (b * v) := by rw [← h2]
      _ = lx k * (a * v) := by ring
  have h_au : 1 - a * u ∈ IsLocalRing.maximalIdeal (NodeLocal k) :=
    mem_max_of_lx_sq_mul_eq_zero (by rw [hu_mul, ← mul_assoc, lx_mul_ly, zero_mul])
  have h_bv : 1 - b * v ∈ IsLocalRing.maximalIdeal (NodeLocal k) :=
    mem_max_of_ly_sq_mul_eq_zero (by rw [hv_mul, ← mul_assoc, ly_mul_lx, zero_mul])
  have h_bu : b * u ∈ IsLocalRing.maximalIdeal (NodeLocal k) :=
    mem_max_of_ly_sq_mul_eq_zero (by rw [← hu_mul, ← mul_assoc, ly_mul_lx, zero_mul])
  letI : CommRing (NodeLocal k) := OreLocalization.instCommRing
  let π := IsLocalRing.residue (NodeLocal k)
  have h1' : π a * π u = 1 := by
    have h0 : π (1 - a * u) = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr h_au
    rw [map_sub, map_one, map_mul, sub_eq_zero] at h0
    exact h0.symm
  have h2' : π b * π v = 1 := by
    have h0 : π (1 - b * v) = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr h_bv
    rw [map_sub, map_one, map_mul, sub_eq_zero] at h0
    exact h0.symm
  have h3' : π b * π u = 0 := by
    have h0 : π (b * u) = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr h_bu
    rwa [map_mul] at h0
  have hbu0 : π b = 0 := by
    calc π b = π b * 1 := (mul_one _).symm
      _ = π b * (π u * π a) := by rw [mul_comm (π u), h1']
      _ = (π b * π u) * π a := by ring
      _ = 0 := by rw [h3', zero_mul]
  rw [hbu0, zero_mul] at h2'
  exact zero_ne_one h2'

end Helpers

section ResHelpers

-- 2-periodic free resolution of NodeResidue k over NodeLocal k
private noncomputable def resObj (k : Type u) [Field k] : ℕ → ModuleCat.{u} (NodeLocal k)
  | 0 => ModuleCat.of (NodeLocal k) (NodeLocal k)
  | _ + 1 => ModuleCat.of (NodeLocal k) (NodeLocal k × NodeLocal k)

private noncomputable def resD (k : Type u) [Field k] : ∀ n : ℕ, resObj k (n + 1) ⟶ resObj k n
  | 0 => ModuleCat.ofHom
      { toFun := fun p => lx k * p.1 + ly k * p.2
        map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add]; ring
        map_smul' := fun r p => by
          change lx k * (r * p.1) + ly k * (r * p.2) = r * (lx k * p.1 + ly k * p.2)
          ring }
  | n + 1 =>
      if n % 2 = 0 then
        ModuleCat.ofHom
          { toFun := fun p => (ly k * p.1, lx k * p.2)
            map_add' := fun p q => by ext <;> simp <;> ring
            map_smul' := fun r p => by
              change (ly k * (r * p.1), lx k * (r * p.2)) = (r * (ly k * p.1), r * (lx k * p.2))
              exact Prod.ext (by ring) (by ring) }
      else
        ModuleCat.ofHom
          { toFun := fun p => (lx k * p.1, ly k * p.2)
            map_add' := fun p q => by ext <;> simp <;> ring
            map_smul' := fun r p => by
              change (lx k * (r * p.1), ly k * (r * p.2)) = (r * (lx k * p.1), r * (ly k * p.2))
              exact Prod.ext (by ring) (by ring) }

private lemma resD_comp_resD {k : Type u} [Field k] (n : ℕ) : resD k (n + 1) ≫ resD k n = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  cases n with
  | zero =>
    change lx k * (ly k * p.1) + ly k * (lx k * p.2) = 0
    rw [← mul_assoc, lx_mul_ly, zero_mul, ← mul_assoc, ly_mul_lx, zero_mul, add_zero]
  | succ m =>
    simp only [resD]
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      simp only [hm, hm1, ↓reduceIte]
      change (ly k * (lx k * p.1), lx k * (ly k * p.2)) = (0, 0)
      rw [← mul_assoc, ly_mul_lx, zero_mul, ← mul_assoc, lx_mul_ly, zero_mul]
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp only [hm, hm1, ↓reduceIte]
      change (lx k * (ly k * p.1), ly k * (lx k * p.2)) = (0, 0)
      rw [← mul_assoc, lx_mul_ly, zero_mul, ← mul_assoc, ly_mul_lx, zero_mul]

private noncomputable def resComplex (k : Type u) [Field k] :
    ChainComplex (ModuleCat.{u} (NodeLocal k)) ℕ :=
  ChainComplex.of (resObj k) (resD k) (resD_comp_resD)

private noncomputable def resAug (k : Type u) [Field k] :
    resObj k 0 ⟶ NodeResidue k :=
  letI : Module (NodeLocal k) (IsLocalRing.ResidueField (NodeLocal k)) :=
    (IsLocalRing.residue (NodeLocal k)).toModule
  ModuleCat.ofHom
    { toFun := IsLocalRing.residue (NodeLocal k)
      map_add' := fun a b => map_add _ a b
      map_smul' := fun r a => map_mul _ r a }

private lemma resD_zero_comp_aug {k : Type u} [Field k] : resD k 0 ≫ resAug k = 0 := by
  letI : Module (NodeLocal k) (IsLocalRing.ResidueField (NodeLocal k)) := (IsLocalRing.residue (NodeLocal k)).toModule
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  change IsLocalRing.residue (NodeLocal k) (lx k * p.1 + ly k * p.2) = 0
  have hx : IsLocalRing.residue (NodeLocal k) (lx k) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr lx_mem_max
  have hy : IsLocalRing.residue (NodeLocal k) (ly k) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr ly_mem_max
  simp [map_add, map_mul, hx, hy]

private lemma resObj_projective {k : Type u} [Field k] (n : ℕ) : Projective (resObj k n) := by
  cases n with
  | zero =>
    change Projective (ModuleCat.of (NodeLocal k) (NodeLocal k))
    infer_instance
  | succ m =>
    change Projective (ModuleCat.of (NodeLocal k) (NodeLocal k × NodeLocal k))
    haveI : Module.Projective (NodeLocal k) (NodeLocal k × NodeLocal k) := inferInstance
    infer_instance

private lemma res_exact₀ {k : Type u} [Field k] :
    (ShortComplex.mk (resD k 0) (resAug k) (resD_zero_comp_aug (k := k))).Exact := by
  letI : Module (NodeLocal k) (IsLocalRing.ResidueField (NodeLocal k)) := (IsLocalRing.residue (NodeLocal k)).toModule
  rw [ShortComplex.moduleCat_exact_iff]
  intro (z : NodeLocal k) hz
  have hz' : IsLocalRing.residue (NodeLocal k) z = 0 := hz
  have hm : z ∈ IsLocalRing.maximalIdeal (NodeLocal k) :=
    (IsLocalRing.residue_eq_zero_iff (R := NodeLocal k) z).mp hz'
  rcases mem_max_eq_add hm with ⟨a, b, rfl⟩
  exact ⟨(a, b), rfl⟩

private lemma res_exact_succ {k : Type u} [Field k] (n : ℕ) :
    (ShortComplex.mk (resD k (n + 1)) (resD k n) (resD_comp_resD n)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro p h
  cases n with
  | zero =>
    let a : NodeLocal k := p.1
    let b : NodeLocal k := p.2
    have h' : lx k * a + ly k * b = 0 := h
    have hxx : lx k * (lx k * a) = 0 := by
      calc lx k * (lx k * a) = lx k * (lx k * a + ly k * b) - (lx k * ly k) * b := by ring
        _ = 0 := by rw [h', mul_zero, lx_mul_ly, zero_mul, sub_self]
    have hxx_imp : ∀ x : NodeLocal k, lx k * (lx k * x) = 0 → lx k * x = 0 := by
      intro x hx
      induction x using Localization.induction_on with
      | H q =>
        rcases q with ⟨r, s⟩
        have h0 : Localization.mk (nx k * (nx k * r)) s = Localization.mk 0 1 := by
          have hx' : Localization.mk (nx k) 1 * (Localization.mk (nx k) 1 * Localization.mk r s) = Localization.mk 0 1 := by
            rw [Localization.mk_zero 1]
            exact hx
          rw [Localization.mk_mul, one_mul, Localization.mk_mul, one_mul] at hx'
          exact hx'
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h0
        rcases h0 with ⟨t, ht⟩
        simp only [mul_zero, OneMemClass.coe_one, one_mul] at ht
        have htr : nx k * ((t : NodeRing k) * r) = 0 := by
          apply eq_zero_of_evX_evY
          · have : Polynomial.X * (Polynomial.X * evX k ((t : NodeRing k) * r)) = 0 := by
              have := congr_arg (evX k) ht
              simpa [map_mul, evX_nx, mul_left_comm, mul_assoc] using this
            have := (mul_eq_zero.mp this).resolve_left Polynomial.X_ne_zero
            simpa [map_mul, evX_nx] using this
          · simp [map_mul, evY_nx]
        rw [show lx k = Localization.mk (nx k) 1 from rfl, Localization.mk_mul, one_mul,
            ← Localization.mk_zero 1, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨t, by simp [show (t : NodeRing k) * (nx k * r) = 0 by
          calc (t : NodeRing k) * (nx k * r) = nx k * ((t : NodeRing k) * r) := by ring
            _ = 0 := htr]⟩
    have hx0 : lx k * a = 0 := hxx_imp a hxx
    have hy0 : ly k * b = 0 := by
      rw [hx0, zero_add] at h'
      exact h'
    rcases (lx_mul_eq_zero_iff a).mp hx0 with ⟨w1, hw1⟩
    rcases (ly_mul_eq_zero_iff b).mp hy0 with ⟨w2, hw2⟩
    exact ⟨(w1, w2), Prod.ext hw1.symm hw2.symm⟩
  | succ m =>
    simp only [resD] at h ⊢
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      simp only [hm, hm1, ↓reduceIte] at h ⊢
      have h1 : ly k * p.1 = 0 := congr_arg Prod.fst h
      have h2 : lx k * p.2 = 0 := congr_arg Prod.snd h
      rcases (ly_mul_eq_zero_iff p.1).mp h1 with ⟨w1, hw1⟩
      rcases (lx_mul_eq_zero_iff p.2).mp h2 with ⟨w2, hw2⟩
      exact ⟨(w1, w2), Prod.ext hw1.symm hw2.symm⟩
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp only [hm, hm1, ↓reduceIte] at h ⊢
      have h1 : lx k * p.1 = 0 := congr_arg Prod.fst h
      have h2 : ly k * p.2 = 0 := congr_arg Prod.snd h
      rcases (lx_mul_eq_zero_iff p.1).mp h1 with ⟨w1, hw1⟩
      rcases (ly_mul_eq_zero_iff p.2).mp h2 with ⟨w2, hw2⟩
      exact ⟨(w1, w2), Prod.ext hw1.symm hw2.symm⟩

private noncomputable def resAugHom (k : Type u) [Field k] :
    resComplex k ⟶ (ChainComplex.single₀ (ModuleCat.{u} (NodeLocal k))).obj (NodeResidue k) :=
  HomologicalComplex.mkHomToSingle (K := resComplex k) (j := 0) (resAug k) (fun i hi => by
    obtain rfl : i = 1 := by simpa using hi.symm
    rw [show (resComplex k).d 1 0 = resD k 0 from ChainComplex.of_d (resObj k) (resD k) 0]
    exact resD_zero_comp_aug)

private lemma comp_inv_hom_cancel {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y) (e : Y ≅ Y) :
    (f ≫ e.inv) ≫ e.hom = f := by
  rw [Category.assoc, e.inv_hom_id, Category.comp_id]

private lemma resAugHom_f_zero (k : Type u) [Field k] :
    (resAugHom k).f 0 ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (NodeResidue k)).hom = resAug k := by
  have h1 := HomologicalComplex.mkHomToSingle_f (K := resComplex k) (j := 0) (resAug k) (fun i hi => by
    obtain rfl : i = 1 := by simpa using hi.symm
    rw [show (resComplex k).d 1 0 = resD k 0 from ChainComplex.of_d (resObj k) (resD k) 0]
    exact resD_zero_comp_aug)
  have h2 := congr_arg
    (fun g => g ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (NodeResidue k)).hom) h1
  exact h2.trans (comp_inv_hom_cancel _ _)

private noncomputable def resProj (k : Type u) [Field k] : ProjectiveResolution (NodeResidue k) where
  complex := resComplex k
  projective := resObj_projective
  π := resAugHom k
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2
          ⟨res_exact₀, by
            have hsurj : Function.Surjective (IsLocalRing.residue (NodeLocal k)) :=
              Ideal.Quotient.mk_surjective
            exact (ModuleCat.epi_iff_surjective (resAug k)).mpr hsurj⟩
        exact ShortComplex.isoMk (Iso.refl (resObj k 1)) (Iso.refl (resObj k 0)) (Iso.refl (NodeResidue k))
          (by dsimp only [resComplex, HomologicalComplex.shortComplexFunctor']; simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; exact (ChainComplex.of_d (resObj k) (resD k) 0).symm)
          ((Category.id_comp (resAug k)).trans (resAugHom_f_zero k).symm)
      all_goals rfl
    | succ m =>
      rw [quasiIsoAt_iff_exactAt']
      · rw [HomologicalComplex.exactAt_iff' _ (m + 1 + 1) (m + 1) m (by simp) (by simp)]
        refine (ShortComplex.exact_iff_of_iso ?_).2 (res_exact_succ m)
        exact ShortComplex.isoMk (Iso.refl (resObj k (m + 1 + 1))) (Iso.refl (resObj k (m + 1))) (Iso.refl (resObj k m))
          (by dsimp only [resComplex, HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']; simp [ChainComplex.of_d])
          (by dsimp only [resComplex, HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']; simp [ChainComplex.of_d])
      · apply ChainComplex.exactAt_succ_single_obj⟩

private lemma tor_n_not_isZero (k : Type u) [Field k] :
    letI : CommRing (NodeLocal k) := OreLocalization.instCommRing
    letI : MonoidalCategory (ModuleCat.{u} (NodeLocal k)) := ModuleCat.monoidalCategory
    ∀ n : ℕ, ¬ IsZero (((CategoryTheory.Tor (ModuleCat.{u} (NodeLocal k)) n).obj (NodeResidue k)).obj (NodeResidue k)) := by
  letI : CommRing (NodeLocal k) := OreLocalization.instCommRing
  letI : Module (NodeLocal k) (IsLocalRing.ResidueField (NodeLocal k)) :=
    (IsLocalRing.residue (NodeLocal k)).toModule
  letI : MonoidalCategory (ModuleCat.{u} (NodeLocal k)) := ModuleCat.monoidalCategory
  intro n
  let F := (MonoidalCategory.tensoringLeft (ModuleCat.{u} (NodeLocal k))).obj (NodeResidue k)
  let P := resProj k
  let iso := P.isoLeftDerivedObj F n
  have hd_zero : ∀ i j : ℕ, ((F.mapHomologicalComplex _).obj P.complex).d i j = 0 := by
    intro i j
    by_cases h : (ComplexShape.down ℕ).Rel i j
    · obtain rfl : j + 1 = i := h
      change F.map (P.complex.d (j + 1) j) = 0
      have hcomp : P.complex.d (j + 1) j = resD k j := ChainComplex.of_d (resObj k) (resD k) j
      rw [hcomp]
      have hkill : ∀ {M : Type u} [AddCommGroup M] [Module (NodeLocal k) M] (c : NodeLocal k),
          c ∈ IsLocalRing.maximalIdeal (NodeLocal k) →
          ∀ (t : IsLocalRing.ResidueField (NodeLocal k)) (m : M),
            (t ⊗ₜ[NodeLocal k] (c • m) : TensorProduct (NodeLocal k) (IsLocalRing.ResidueField (NodeLocal k)) M) = 0 := by
        intro M _ _ c hc t m
        have hct : c • t = 0 := by
          change IsLocalRing.residue (NodeLocal k) c * t = 0
          rw [(IsLocalRing.residue_eq_zero_iff _).mpr hc, zero_mul]
        calc (t ⊗ₜ[NodeLocal k] (c • m) : TensorProduct (NodeLocal k) (IsLocalRing.ResidueField (NodeLocal k)) M)
            = c • (t ⊗ₜ[NodeLocal k] m) := TensorProduct.tmul_smul c t m
          _ = (c • t) ⊗ₜ[NodeLocal k] m := (TensorProduct.smul_tmul' c t m).symm
          _ = 0 := by rw [hct, TensorProduct.zero_tmul]
      apply ModuleCat.hom_ext
      refine TensorProduct.ext' fun t m => ?_
      cases j with
      | zero =>
        change t ⊗ₜ[NodeLocal k] (lx k * m.1 + ly k * m.2) = 0
        rw [TensorProduct.tmul_add]
        rw [show lx k * m.1 = lx k • m.1 from rfl, show ly k * m.2 = ly k • m.2 from rfl]
        rw [hkill _ lx_mem_max t m.1, hkill _ ly_mem_max t m.2, add_zero]
      | succ m0 =>
        simp only [resD]
        by_cases hm : m0 % 2 = 0
        · simp only [hm, ↓reduceIte]
          change t ⊗ₜ[NodeLocal k] (ly k * m.1, lx k * m.2) = 0
          have : (ly k * m.1, lx k * m.2) = (ly k • (m.1, (0 : NodeLocal k))) + (lx k • ((0 : NodeLocal k), m.2)) := by
            ext <;> simp [smul_eq_mul]
          rw [this, TensorProduct.tmul_add, hkill _ ly_mem_max t (m.1, 0), hkill _ lx_mem_max t (0, m.2), add_zero]
        · simp only [hm, ↓reduceIte]
          change t ⊗ₜ[NodeLocal k] (lx k * m.1, ly k * m.2) = 0
          have : (lx k * m.1, ly k * m.2) = (lx k • (m.1, (0 : NodeLocal k))) + (ly k • ((0 : NodeLocal k), m.2)) := by
            ext <;> simp [smul_eq_mul]
          rw [this, TensorProduct.tmul_add, hkill _ lx_mem_max t (m.1, 0), hkill _ ly_mem_max t (0, m.2), add_zero]
    · exact ((F.mapHomologicalComplex _).obj P.complex).shape i j h
  let C := (F.mapHomologicalComplex _).obj P.complex
  have hisoH : C.homology n ≅ C.X n := by
    let S := C.sc n
    have hf : S.f = 0 := hd_zero _ _
    have hg : S.g = 0 := hd_zero _ _
    have h1 : IsIso S.homologyπ := S.isIso_homologyπ hf
    haveI h2 : IsIso S.iCycles :=
      ⟨⟨S.liftCycles (𝟙 S.X₂) (by rw [Category.id_comp, hg]),
        by rw [← cancel_mono S.iCycles, Category.assoc, S.liftCycles_i, Category.comp_id, Category.id_comp],
        S.liftCycles_i _ _⟩⟩
    exact (asIso S.homologyπ).symm ≪≫ @asIso _ _ _ _ S.iCycles h2
  have hnotz : ¬ IsZero (C.X n) := by
    intro hz
    have hsub : Subsingleton (C.X n) := ModuleCat.isZero_iff_subsingleton.mp hz
    cases n with
    | zero =>
      let e := TensorProduct.rid (NodeLocal k) (IsLocalRing.ResidueField (NodeLocal k))
      have h10 : (1 : IsLocalRing.ResidueField (NodeLocal k)) = 0 := by
        have h0 := @Subsingleton.elim _ hsub ((1 : IsLocalRing.ResidueField (NodeLocal k)) ⊗ₜ[NodeLocal k] (1 : NodeLocal k)) 0
        have h0' := congr_arg e h0
        have he1 : e ((1 : IsLocalRing.ResidueField (NodeLocal k)) ⊗ₜ[NodeLocal k] (1 : NodeLocal k)) = 1 := by
          change (1 : NodeLocal k) • (1 : IsLocalRing.ResidueField (NodeLocal k)) = 1
          exact one_smul _ _
        have he0 : e 0 = 0 := map_zero e
        exact he1.symm.trans (h0'.trans he0)
      exact one_ne_zero h10
    | succ m =>
      let φ : TensorProduct (NodeLocal k) (IsLocalRing.ResidueField (NodeLocal k)) (NodeLocal k × NodeLocal k) →ₗ[NodeLocal k]
          IsLocalRing.ResidueField (NodeLocal k) :=
        TensorProduct.lift
          { toFun := fun t =>
              { toFun := fun p => p.1 • t
                map_add' := fun p q => add_smul _ _ _
                map_smul' := fun r p => mul_smul _ _ _ }
            map_add' := fun t1 t2 => by apply LinearMap.ext; intro p; exact smul_add p.1 t1 t2
            map_smul' := fun r t => by apply LinearMap.ext; intro p; exact smul_comm p.1 r t }
      have h10 : (1 : IsLocalRing.ResidueField (NodeLocal k)) = 0 := by
        have h0 := @Subsingleton.elim _ hsub ((1 : IsLocalRing.ResidueField (NodeLocal k)) ⊗ₜ[NodeLocal k] ((1 : NodeLocal k), (0 : NodeLocal k))) 0
        have h0' := congr_arg φ h0
        have hφ1 : φ ((1 : IsLocalRing.ResidueField (NodeLocal k)) ⊗ₜ[NodeLocal k] ((1 : NodeLocal k), (0 : NodeLocal k))) = 1 := by
          change (1 : NodeLocal k) • (1 : IsLocalRing.ResidueField (NodeLocal k)) = 1
          exact one_smul _ _
        have hφ0 : φ 0 = 0 := map_zero φ
        exact hφ1.symm.trans (h0'.trans hφ0)
      exact one_ne_zero h10
  intro htz
  exact hnotz ((htz.of_iso iso.symm).of_iso hisoH.symm)

end ResHelpers

theorem OMA.solution : type_of% @OMA.S_mo_426079.main := by
  intro k _
  exact ⟨nodeLocal_isReduced k, nodeLocal_isNoetherian k, nodeLocal_max_not_principal k, tor_n_not_isZero k⟩

import OMAStatements.S_mo_223396
import Mathlib

open scoped Topology
open OMA.S_mo_223396

namespace OMA_mo_223396_aux

private lemma reflect_invol {a : ℂ} (ha : a ^ 3 = 1) (v : ℂ × ℂ) :
    reflect a (reflect a v) = v := by
  ext <;> simp [reflect]
  · calc a ^ 2 * (a * v.1) = a ^ 3 * v.1 := by ring
      _ = v.1 := by rw [ha, one_mul]
  · calc a * (a ^ 2 * v.2) = a ^ 3 * v.2 := by ring
      _ = v.2 := by rw [ha, one_mul]

private lemma reflect_add (a : ℂ) (u v : ℂ × ℂ) :
    reflect a (u + v) = reflect a u + reflect a v := by
  ext <;> simp [reflect] <;> ring

private lemma reflect_sub (a : ℂ) (u v : ℂ × ℂ) :
    reflect a (u - v) = reflect a u - reflect a v := by
  ext <;> simp [reflect] <;> ring

private lemma reflect_smul (a c : ℂ) (v : ℂ × ℂ) :
    reflect a (c • v) = c • reflect a v := by
  ext <;> simp [reflect] <;> ring

private lemma reflect_gen {a : ℂ} (ha : a ^ 3 = 1) (v : ℂ × ℂ) :
    reflect a (gen a v) = -gen a v := by
  rw [gen, reflect_smul, reflect_sub, reflect_invol ha]
  ext <;> simp <;> ring

private lemma gen_add_gen {a : ℂ} (ha : a ^ 3 = 1) (v : ℂ × ℂ) :
    gen a (gen a v) = gen a v := by
  rw [gen, reflect_gen ha]
  ext <;> simp <;> ring

private lemma hasDerivAt_reflect {a : ℂ} {v : ℝ → ℂ × ℂ} {v' : ℂ × ℂ} {t : ℝ}
    (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => reflect a (v s)) (reflect a v') t := by
  have h1 : HasDerivAt (fun s => (v s).1) v'.1 t := hv.fst
  have h2 : HasDerivAt (fun s => (v s).2) v'.2 t := hv.snd
  exact (h2.const_mul (a ^ 2)).prodMk (h1.const_mul a)

private lemma hasDerivAt_phase {φ : ℝ → ℝ} (hcd : ContDiff ℝ ⊤ φ) (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s => Complex.exp (c * Complex.I * Real.pi * (φ s : ℂ)))
      (c * Complex.I * Real.pi * ((deriv φ t : ℝ) : ℂ) *
        Complex.exp (c * Complex.I * Real.pi * (φ t : ℂ))) t := by
  have hφ : HasDerivAt φ (deriv φ t) t :=
    (hcd.differentiable (by simp)).differentiableAt.hasDerivAt
  have hφc : HasDerivAt (fun s : ℝ => (φ s : ℂ)) ((deriv φ t : ℝ) : ℂ) t :=
    hφ.ofReal_comp
  have hlin : HasDerivAt (fun s : ℝ => c * Complex.I * Real.pi * (φ s : ℂ))
      (c * Complex.I * Real.pi * ((deriv φ t : ℝ) : ℂ)) t :=
    hφc.const_mul (c * Complex.I * Real.pi)
  have hexp := hlin.cexp
  simpa [mul_comm, mul_left_comm, mul_assoc] using hexp

private lemma solution_formula {φ : ℝ → ℝ} (hcd : ContDiff ℝ ⊤ φ) (hφ0 : φ 0 = 0)
    {a : ℂ} (ha : a ^ 3 = 1) {v : ℝ → ℂ × ℂ} (hv : IsUnderpassSolution φ a v) :
    ∀ t : ℝ, v t =
      (1 / 2 : ℂ) • (v 0 + reflect a (v 0)) +
      Complex.exp (Complex.I * Real.pi * (φ t : ℂ)) •
        ((1 / 2 : ℂ) • (v 0 - reflect a (v 0))) := by
  let vp : ℝ → ℂ × ℂ := fun t => (1 / 2 : ℂ) • (v t + reflect a (v t))
  let vm : ℝ → ℂ × ℂ := fun t => gen a (v t)
  have hvp_deriv : ∀ t : ℝ, HasDerivAt vp 0 t := by
    intro t
    have h1 := hv t
    have h2 := hasDerivAt_reflect (a := a) h1
    have hsum := (h1.add h2).const_smul (1 / 2 : ℂ)
    have hzero : (1 / 2 : ℂ) •
        ((Complex.I * Real.pi * ((deriv φ t : ℝ) : ℂ)) • gen a (v t) +
          reflect a ((Complex.I * Real.pi * ((deriv φ t : ℝ) : ℂ)) • gen a (v t))) = 0 := by
      rw [reflect_smul, reflect_gen ha, smul_neg, add_neg_cancel, smul_zero]
    rw [hzero] at hsum
    exact hsum
  have hvp_const : ∀ t : ℝ, vp t = vp 0 := by
    intro t
    exact is_const_of_deriv_eq_zero (fun s => (hvp_deriv s).differentiableAt)
      (fun s => (hvp_deriv s).deriv) t 0
  have hvm_deriv : ∀ t : ℝ,
      HasDerivAt vm ((Complex.I * Real.pi * ((deriv φ t : ℝ) : ℂ)) • vm t) t := by
    intro t
    have h1 := hv t
    have h2 := hasDerivAt_reflect (a := a) h1
    have hsub := (h1.sub h2).const_smul (1 / 2 : ℂ)
    have heq : (1 / 2 : ℂ) •
        ((Complex.I * Real.pi * ((deriv φ t : ℝ) : ℂ)) • gen a (v t) -
          reflect a ((Complex.I * Real.pi * ((deriv φ t : ℝ) : ℂ)) • gen a (v t))) =
        (Complex.I * Real.pi * ((deriv φ t : ℝ) : ℂ)) • vm t := by
      rw [reflect_smul, reflect_gen ha, smul_neg, sub_neg_eq_add]
      ext <;> simp [vm] <;> ring
    rw [heq] at hsub
    exact hsub
  let w : ℝ → ℂ × ℂ :=
    fun t => Complex.exp ((-1 : ℂ) * Complex.I * Real.pi * (φ t : ℂ)) • vm t
  have hw_deriv : ∀ t : ℝ, HasDerivAt w 0 t := by
    intro t
    have hp := hasDerivAt_phase hcd (-1) t
    have hsmul := hp.smul (hvm_deriv t)
    have hzero :
        Complex.exp ((-1 : ℂ) * Complex.I * Real.pi * (φ t : ℂ)) •
            ((Complex.I * Real.pi * ((deriv φ t : ℝ) : ℂ)) • vm t) +
          ((-1 : ℂ) * Complex.I * Real.pi * ((deriv φ t : ℝ) : ℂ) *
            Complex.exp ((-1 : ℂ) * Complex.I * Real.pi * (φ t : ℂ))) • vm t = 0 := by
      ext <;> simp [smul_eq_mul] <;> ring
    rw [hzero] at hsmul
    exact hsmul
  have hw_const : ∀ t : ℝ, w t = w 0 := by
    intro t
    exact is_const_of_deriv_eq_zero (fun s => (hw_deriv s).differentiableAt)
      (fun s => (hw_deriv s).deriv) t 0
  have hvm_eq : ∀ t : ℝ,
      vm t = Complex.exp (Complex.I * Real.pi * (φ t : ℂ)) • vm 0 := by
    intro t
    have ht := hw_const t
    simp only [w, hφ0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at ht
    have hmul := congrArg
      (fun z : ℂ × ℂ => Complex.exp (Complex.I * Real.pi * (φ t : ℂ)) • z) ht
    rw [smul_smul, ← Complex.exp_add] at hmul
    have hexp0 : Complex.I * Real.pi * (φ t : ℂ) +
        (-1 : ℂ) * Complex.I * Real.pi * (φ t : ℂ) = 0 := by ring
    rw [hexp0, Complex.exp_zero, one_smul] at hmul
    exact hmul
  intro t
  have hdecomp : v t = vp t + vm t := by
    ext <;> simp [vp, vm, gen] <;> ring
  rw [hdecomp, hvp_const t, hvm_eq t]
  rfl

private lemma exists_solution {φ : ℝ → ℝ} (hcd : ContDiff ℝ ⊤ φ) (hφ0 : φ 0 = 0)
    (hφ1 : φ 1 = 1) (hdφ0 : deriv φ 0 = 0) (hdφ1 : deriv φ 1 = 0)
    {a : ℂ} (ha : a ^ 3 = 1) (v₀ : ℂ × ℂ) :
    ∃ v : ℝ → ℂ × ℂ,
      IsUnderpassSolution φ a v ∧ v 0 = v₀ ∧ v 1 = reflect a v₀ ∧
      deriv v 0 = 0 ∧ deriv v 1 = 0 ∧
      ∀ w : ℝ → ℂ × ℂ, IsUnderpassSolution φ a w → w 0 = v₀ → w = v := by
  let vp0 : ℂ × ℂ := (1 / 2 : ℂ) • (v₀ + reflect a v₀)
  let vm0 : ℂ × ℂ := (1 / 2 : ℂ) • (v₀ - reflect a v₀)
  let v : ℝ → ℂ × ℂ :=
    fun t => vp0 + Complex.exp (Complex.I * Real.pi * (φ t : ℂ)) • vm0
  have hgen_vp0 : gen a vp0 = 0 := by
    rw [gen, reflect_smul, reflect_add, reflect_invol ha]
    ext <;> simp [vp0] <;> ring
  have hgen_vm0 : gen a vm0 = vm0 := by
    rw [gen, reflect_smul, reflect_sub, reflect_invol ha]
    ext <;> simp [vm0] <;> ring
  have hgen_v : ∀ t : ℝ,
      gen a (v t) = Complex.exp (Complex.I * Real.pi * (φ t : ℂ)) • vm0 := by
    intro t
    have hlin : ∀ (u w : ℂ × ℂ), gen a (u + w) = gen a u + gen a w := by
      intro u w; rw [gen, reflect_add, gen, gen]; ext <;> simp <;> ring
    have hsm : ∀ (c : ℂ) (w : ℂ × ℂ), gen a (c • w) = c • gen a w := by
      intro c w; rw [gen, reflect_smul, gen]; ext <;> simp <;> ring
    simp only [v, hlin, hgen_vp0, zero_add, hsm, hgen_vm0]
  have hsol : IsUnderpassSolution φ a v := by
    intro t
    have hp : HasDerivAt (fun s => Complex.exp (Complex.I * Real.pi * (φ s : ℂ)))
        (Complex.I * Real.pi * ((deriv φ t : ℝ) : ℂ) *
          Complex.exp (Complex.I * Real.pi * (φ t : ℂ))) t := by
      simpa using hasDerivAt_phase hcd 1 t
    have hsm := hp.smul_const vm0
    have hadd := (hasDerivAt_const t vp0).add hsm
    rw [zero_add] at hadd
    have heq : (Complex.I * Real.pi * ((deriv φ t : ℝ) : ℂ) *
        Complex.exp (Complex.I * Real.pi * (φ t : ℂ))) • vm0 =
        (Complex.I * Real.pi * ((deriv φ t : ℝ) : ℂ)) • gen a (v t) := by
      rw [hgen_v t]
      ext <;> simp [vm0, smul_eq_mul] <;> ring
    rw [heq] at hadd
    exact hadd
  refine ⟨v, hsol, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [v, hφ0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
    ext <;> simp [vp0, vm0] <;> ring
  · simp only [v, hφ1, Complex.ofReal_one, mul_one]
    rw [show Complex.I * Real.pi = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
    ext <;> simp [vp0, vm0] <;> ring
  · have h0 := (hsol 0).deriv
    simp [hdφ0] at h0
    exact h0
  · have h1 := (hsol 1).deriv
    simp [hdφ1] at h1
    exact h1
  · intro w hw hw0
    funext t
    rw [solution_formula hcd hφ0 ha hw t, hw0]

private lemma omega_cube : omega ^ 3 = 1 := by
  unfold omega
  rw [← Complex.exp_nat_mul]
  have h : (3 : ℕ) * (2 * Complex.I * Real.pi / 3) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma omega_ne_one : omega ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  simp only [omega, Complex.one_im] at him
  have heq : 2 * Complex.I * Real.pi / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.exp_ofReal_mul_I_im] at him
  have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith

private lemma omega_sq_ne_one : omega ^ 2 ≠ 1 := by
  intro h
  apply omega_ne_one
  calc omega = omega ^ 3 * (omega ^ 2)⁻¹ := by
        have h0 : omega ^ 2 ≠ 0 := by rw [h]; exact one_ne_zero
        rw [show omega ^ 3 = omega * omega ^ 2 by ring, mul_assoc, mul_inv_cancel₀ h0, mul_one]
    _ = 1 := by rw [omega_cube, h, inv_one, mul_one]

private lemma omega_pow_ne_zero (n : ℕ) : omega ^ n ≠ 0 := by
  intro h
  have h3 := congrArg (fun z : ℂ => z ^ 3) h
  simp only [zero_pow (by norm_num : 3 ≠ 0)] at h3
  rw [← pow_mul, mul_comm, pow_mul, omega_cube, one_pow] at h3
  exact one_ne_zero h3

private lemma omega_sq_ne_omega : omega ^ 2 ≠ omega := by
  intro h
  apply omega_ne_one
  have h0 : omega ≠ 0 := by simpa using omega_pow_ne_zero 1
  exact mul_left_cancel₀ h0 (by rw [mul_one, ← sq]; exact h)

private lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  decide +revert

private lemma encode_injective : Function.Injective encode := by
  intro a b hab
  have h1 : omega ^ a.val = omega ^ b.val := congrArg Prod.fst hab
  have hv0 : (0 : ZMod 3).val = 0 := by decide
  have hv1 : (1 : ZMod 3).val = 1 := by decide
  have hv2 : (2 : ZMod 3).val = 2 := by decide
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl
  all_goals first
    | rfl
    | (exfalso; simp only [hv0, hv1, hv2, pow_zero, pow_one] at h1;
        first
        | exact omega_ne_one h1
        | exact omega_ne_one h1.symm
        | exact omega_sq_ne_one h1
        | exact omega_sq_ne_one h1.symm
        | exact omega_sq_ne_omega h1
        | exact omega_sq_ne_omega h1.symm)

private lemma omega_pow_mod (n : ℕ) : omega ^ n = omega ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3]
  rw [pow_add, pow_mul, omega_cube, one_pow, one_mul]

private lemma reflect_encode (a b : ZMod 3) :
    reflect (encode a).1 (encode b) = encode (2 * a - b) := by
  have h3 : omega ^ 3 = 1 := omega_cube
  have h4 : omega ^ 4 = omega := by rw [omega_pow_mod]; exact pow_one omega
  have h5 : omega ^ 5 = omega ^ 2 := by rw [omega_pow_mod]
  have h6 : omega ^ 6 = 1 := by rw [omega_pow_mod]; exact pow_zero omega
  have hv0 : (0 : ZMod 3).val = 0 := by decide
  have hv1 : (1 : ZMod 3).val = 1 := by decide
  have hv2 : (2 : ZMod 3).val = 2 := by decide
  have hn0 : (-(0 : ZMod 3)) = 0 := by decide
  have hn1 : (-(1 : ZMod 3)) = 2 := by decide
  have hn2 : (-(2 : ZMod 3)) = 1 := by decide
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl
  all_goals
    ext <;>
    simp only [reflect, encode, show (2 * (0 : ZMod 3) - 0) = 0 by decide,
      show (2 * (0 : ZMod 3) - 1) = 2 by decide, show (2 * (0 : ZMod 3) - 2) = 1 by decide,
      show (2 * (1 : ZMod 3) - 0) = 2 by decide, show (2 * (1 : ZMod 3) - 1) = 1 by decide,
      show (2 * (1 : ZMod 3) - 2) = 0 by decide, show (2 * (2 : ZMod 3) - 0) = 1 by decide,
      show (2 * (2 : ZMod 3) - 1) = 0 by decide, show (2 * (2 : ZMod 3) - 2) = 2 by decide,
      hn0, hn1, hn2, hv0, hv1, hv2] <;>
    ring_nf <;>
    simp [h3, h4, h5, h6]

private def ColorValid (D : KnotDiagram) (c : Fin D.numArcs → ZMod 3) : Prop :=
  ∀ cr ∈ D.crossings, c cr.underOut = 2 * c cr.over - c cr.underIn

private lemma consistent_iff {φ : ℝ → ℝ} (hφ : IsSmoothClock φ)
    (D : KnotDiagram) (s : Fin D.numArcs → ℂ × ℂ) :
    IsConsistentState φ D s ↔
      ∃ c : Fin D.numArcs → ZMod 3, (∀ i, s i = encode (c i)) ∧ ColorValid D c := by
  have hode : ∀ a b : ZMod 3, ∀ v₁ : ℂ × ℂ,
      SolvesUnderpassODE φ (encode a).1 (encode b) v₁ ↔ v₁ = encode (2 * a - b) := by
    intro a b v₁
    have ha3 : (encode a).1 ^ 3 = 1 := by
      change (omega ^ a.val) ^ 3 = 1
      rw [← pow_mul, mul_comm a.val 3, pow_mul, omega_cube, one_pow]
    constructor
    · rintro ⟨v, hv, hv0, hv1⟩
      obtain ⟨u, _, hu0, hu1, _, _, huniq⟩ :=
        exists_solution hφ.1 hφ.2.1 hφ.2.2.1 hφ.2.2.2.1 hφ.2.2.2.2 ha3 (encode b)
      have heq := huniq v hv hv0
      rw [← hv1, heq, hu1, reflect_encode]
    · rintro rfl
      obtain ⟨u, hu, hu0, hu1, _, _, _⟩ :=
        exists_solution hφ.1 hφ.2.1 hφ.2.2.1 hφ.2.2.2.1 hφ.2.2.2.2 ha3 (encode b)
      exact ⟨u, hu, hu0, by rw [hu1, reflect_encode]⟩
  constructor
  · rintro ⟨hcol, hcr⟩
    choose c hc using hcol
    refine ⟨c, hc, ?_⟩
    intro cr hmem
    have h := hcr cr hmem
    rw [hc cr.over, hc cr.underIn, hc cr.underOut, hode] at h
    exact encode_injective h
  · rintro ⟨c, hc, hvalid⟩
    refine ⟨fun i => ⟨c i, hc i⟩, ?_⟩
    intro cr hmem
    rw [hc cr.over, hc cr.underIn, hc cr.underOut, hode]
    exact congrArg encode (hvalid cr hmem)

private noncomputable def stateEquivColor {φ : ℝ → ℝ} (hφ : IsSmoothClock φ)
    (D : KnotDiagram) :
    {s // IsConsistentState φ D s} ≃ {c : Fin D.numArcs → ZMod 3 // ColorValid D c} where
  toFun s :=
    ⟨Classical.choose ((consistent_iff hφ D s.1).mp s.2),
      (Classical.choose_spec ((consistent_iff hφ D s.1).mp s.2)).2⟩
  invFun c :=
    ⟨fun i => encode (c.1 i), (consistent_iff hφ D _).mpr ⟨c.1, fun _ => rfl, c.2⟩⟩
  left_inv s := by
    apply Subtype.ext
    funext i
    exact ((Classical.choose_spec ((consistent_iff hφ D s.1).mp s.2)).1 i).symm
  right_inv c := by
    apply Subtype.ext
    funext i
    exact encode_injective
      ((Classical.choose_spec ((consistent_iff hφ D _).mp
        ((consistent_iff hφ D _).mpr ⟨c.1, fun _ => rfl, c.2⟩))).1 i).symm

private lemma zmod3_inv (x y : ZMod 3) : 2 * x - (2 * x - y) = y := by ring

private lemma zmod3_self (x : ZMod 3) : 2 * x - x = x := by ring

private lemma zmod3_trefoil_1 (x y : ZMod 3) : 2 * y - (2 * x - y) = x := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  linear_combination (y - x) * h3

private lemma zmod3_trefoil_2 (x y : ZMod 3) : 2 * (2 * x - y) - x = y := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  linear_combination (x - y) * h3

private lemma zmod3_r3 (x v t : ZMod 3) :
    2 * (2 * x - v) - (2 * x - t) = 2 * x - (2 * v - t) := by
  ring

private def snocZ {n : ℕ} (p : Fin n → ZMod 3) (x : ZMod 3) : Fin (n + 1) → ZMod 3 :=
  fun i => if h : i.val < n then p ⟨i.val, h⟩ else x

private lemma snocZ_last {n : ℕ} (p : Fin n → ZMod 3) (x : ZMod 3) :
    snocZ p x (Fin.last n) = x := by
  simp [snocZ]

private lemma snocZ_castSucc {n : ℕ} (p : Fin n → ZMod 3) (x : ZMod 3) (i : Fin n) :
    snocZ p x i.castSucc = p i := by
  simp [snocZ, i.isLt]

end OMA_mo_223396_aux

open OMA_mo_223396_aux in
theorem OMA.solution : type_of% @OMA.S_mo_223396.main := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun t : ℝ => 3 * t ^ 2 - 2 * t ^ 3, by fun_prop, by norm_num, by norm_num, ?_, ?_⟩
    · have h : HasDerivAt (fun t : ℝ => 3 * t ^ 2 - 2 * t ^ 3) 0 0 := by
        have h1 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul (3 : ℝ)
        have h2 := (hasDerivAt_pow 3 (0 : ℝ)).const_mul (2 : ℝ)
        have h3 := h1.fun_sub h2
        rw [show (3 : ℝ) * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) -
            (2 : ℝ) * ((3 : ℕ) * (0 : ℝ) ^ (3 - 1)) = 0 by norm_num] at h3
        exact h3
      exact h.deriv
    · have h : HasDerivAt (fun t : ℝ => 3 * t ^ 2 - 2 * t ^ 3) 0 1 := by
        have h1 := (hasDerivAt_pow 2 (1 : ℝ)).const_mul (3 : ℝ)
        have h2 := (hasDerivAt_pow 3 (1 : ℝ)).const_mul (2 : ℝ)
        have h3 := h1.fun_sub h2
        rw [show (3 : ℝ) * ((2 : ℕ) * (1 : ℝ) ^ (2 - 1)) -
            (2 : ℝ) * ((3 : ℕ) * (1 : ℝ) ^ (3 - 1)) = 0 by norm_num] at h3
        exact h3
      exact h.deriv
  · intro φ hφ
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a ha
      refine ⟨?_, ?_, ?_⟩
      · intro v hv hfix t
        rw [solution_formula hφ.1 hφ.2.1 ha hv t, hfix]
        ext <;> simp <;> ring
      · intro v hv hneg t
        rw [solution_formula hφ.1 hφ.2.1 ha hv t, hneg]
        ext <;> simp <;> ring
      · intro v₀
        exact exists_solution hφ.1 hφ.2.1 hφ.2.2.1 hφ.2.2.2.1 hφ.2.2.2.2 ha v₀
    · refine ⟨omega_cube, omega_ne_one, encode_injective, ?_⟩
      intro a b v₁
      have ha3 : (encode a).1 ^ 3 = 1 := by
        change (omega ^ a.val) ^ 3 = 1
        rw [← pow_mul, mul_comm a.val 3, pow_mul, omega_cube, one_pow]
      constructor
      · rintro ⟨v, hv, hv0, hv1⟩
        obtain ⟨u, _, hu0, hu1, _, _, huniq⟩ :=
          exists_solution hφ.1 hφ.2.1 hφ.2.2.1 hφ.2.2.2.1 hφ.2.2.2.2 ha3 (encode b)
        rw [← hv1, huniq v hv hv0, hu1, reflect_encode]
      · rintro rfl
        obtain ⟨u, hu, hu0, hu1, _, _, _⟩ :=
          exists_solution hφ.1 hφ.2.1 hφ.2.2.1 hφ.2.2.2.1 hφ.2.2.2.2 ha3 (encode b)
        exact ⟨u, hu, hu0, by rw [hu1, reflect_encode]⟩
    · constructor
      · have e : {s // IsConsistentState φ unknot s} ≃ ZMod 3 :=
          (stateEquivColor hφ unknot).trans
            { toFun := fun c => c.1 (0 : Fin 1)
              invFun := fun x => ⟨fun _ => x, fun cr hcr => by cases hcr⟩
              left_inv := fun c => by
                apply Subtype.ext; funext i
                have hi : ∀ j : Fin 1, j = 0 := by decide
                have hci : i = (0 : Fin 1) := hi i
                change c.1 (0 : Fin 1) = c.1 i
                rw [hci]
              right_inv := fun _ => rfl }
        rw [Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]
      · have e : {s // IsConsistentState φ trefoil s} ≃ ZMod 3 × ZMod 3 :=
          (stateEquivColor hφ trefoil).trans
            { toFun := fun c => (c.1 (0 : Fin 3), c.1 (1 : Fin 3))
              invFun := fun p =>
                ⟨![p.1, p.2, 2 * p.1 - p.2], by
                  intro cr hcr
                  change cr ∈ [⟨(0 : Fin 3), (1 : Fin 3), (2 : Fin 3)⟩,
                    ⟨(1 : Fin 3), (2 : Fin 3), (0 : Fin 3)⟩,
                    ⟨(2 : Fin 3), (0 : Fin 3), (1 : Fin 3)⟩] at hcr
                  rcases List.mem_cons.mp hcr with rfl | hcr
                  · rfl
                  · rcases List.mem_cons.mp hcr with rfl | hcr
                    · exact (zmod3_trefoil_1 p.1 p.2).symm
                    · rcases List.mem_cons.mp hcr with rfl | hcr
                      · exact (zmod3_trefoil_2 p.1 p.2).symm
                      · cases hcr⟩
              left_inv := fun c => by
                apply Subtype.ext; funext i
                have h0 : c.1 (2 : Fin 3) = 2 * c.1 (0 : Fin 3) - c.1 (1 : Fin 3) :=
                  c.2 ⟨(0 : Fin 3), (1 : Fin 3), (2 : Fin 3)⟩ List.mem_cons_self
                change ![c.1 (0 : Fin 3), c.1 (1 : Fin 3),
                  2 * c.1 (0 : Fin 3) - c.1 (1 : Fin 3)] i = c.1 i
                have hi : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
                rcases hi i with rfl | rfl | rfl
                · rfl
                · rfl
                · exact h0.symm
              right_inv := fun p => rfl }
        rw [Nat.card_congr e, Nat.card_eq_fintype_card]
        simp [ZMod.card]
    · intro D a b c
      refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
      · let r1Equiv :
            {col : Fin D.numArcs → ZMod 3 // ColorValid D col} ≃
            {col : Fin (D.numArcs + 1) → ZMod 3 // ColorValid (addR1 D a) col} :=
          { toFun := fun f =>
              ⟨snocZ f.1 (f.1 a), by
                intro cr hcr
                change cr ∈ _ :: _ at hcr
                rcases List.mem_cons.mp hcr with rfl | hcr
                · simp only [snocZ_last, snocZ_castSucc, zmod3_self]
                · rcases List.mem_map.mp hcr with ⟨cr₀, hcr₀, rfl⟩
                  simp only [snocZ_castSucc]
                  exact f.2 cr₀ hcr₀⟩
            invFun := fun g =>
              ⟨fun i => g.1 i.castSucc, by
                intro cr₀ hcr₀
                exact g.2 ⟨cr₀.over.castSucc, cr₀.underIn.castSucc, cr₀.underOut.castSucc⟩
                  (List.mem_cons_of_mem _ (List.mem_map_of_mem hcr₀))⟩
            left_inv := fun f => by
              apply Subtype.ext; funext i
              exact snocZ_castSucc f.1 (f.1 a) i
            right_inv := fun g => by
              apply Subtype.ext; funext i
              refine Fin.lastCases ?_ ?_ i
              · have h := g.2 ⟨a.castSucc, a.castSucc, Fin.last D.numArcs⟩
                  List.mem_cons_self
                dsimp only
                rw [snocZ_last]
                dsimp only at h
                rw [h, zmod3_self]
              · intro j
                dsimp only
                exact snocZ_castSucc _ _ j }
        exact ⟨(stateEquivColor hφ D).trans (r1Equiv.trans (stateEquivColor hφ (addR1 D a)).symm)⟩
      · let r2Equiv :
            {col : Fin D.numArcs → ZMod 3 // ColorValid D col} ≃
            {col : Fin (D.numArcs + 2) → ZMod 3 // ColorValid (addR2 D a b) col} :=
          { toFun := fun f =>
              ⟨snocZ (snocZ f.1 (2 * f.1 a - f.1 b)) (f.1 b), by
                intro cr hcr
                change cr ∈ _ :: _ :: _ at hcr
                rcases List.mem_cons.mp hcr with rfl | hcr
                · simp only [snocZ_castSucc, snocZ_last]
                · rcases List.mem_cons.mp hcr with rfl | hcr
                  · simp only [snocZ_last, snocZ_castSucc, zmod3_inv]
                  · rcases List.mem_map.mp hcr with ⟨cr₀, hcr₀, rfl⟩
                    simp only [snocZ_castSucc]
                    exact f.2 cr₀ hcr₀⟩
            invFun := fun g =>
              ⟨fun i => g.1 i.castSucc.castSucc, by
                intro cr₀ hcr₀
                exact g.2
                  ⟨cr₀.over.castSucc.castSucc, cr₀.underIn.castSucc.castSucc,
                    cr₀.underOut.castSucc.castSucc⟩
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hcr₀)))⟩
            left_inv := fun f => by
              apply Subtype.ext; funext i
              simp only [snocZ_castSucc]
            right_inv := fun g => by
              apply Subtype.ext; funext i
              refine Fin.lastCases ?_ ?_ i
              · have h1 : g.1 (Fin.last D.numArcs).castSucc =
                    2 * g.1 a.castSucc.castSucc - g.1 b.castSucc.castSucc :=
                  g.2 ⟨a.castSucc.castSucc, b.castSucc.castSucc, (Fin.last D.numArcs).castSucc⟩
                    List.mem_cons_self
                have h2 : g.1 (Fin.last (D.numArcs + 1)) =
                    2 * g.1 a.castSucc.castSucc - g.1 (Fin.last D.numArcs).castSucc :=
                  g.2 ⟨a.castSucc.castSucc, (Fin.last D.numArcs).castSucc, Fin.last (D.numArcs + 1)⟩
                    (List.mem_cons_of_mem _ List.mem_cons_self)
                dsimp only
                rw [snocZ_last, h2, h1, zmod3_inv]
              · intro j
                refine Fin.lastCases ?_ ?_ j
                · have h1 : g.1 (Fin.last D.numArcs).castSucc =
                      2 * g.1 a.castSucc.castSucc - g.1 b.castSucc.castSucc :=
                    g.2 ⟨a.castSucc.castSucc, b.castSucc.castSucc, (Fin.last D.numArcs).castSucc⟩
                      List.mem_cons_self
                  dsimp only
                  rw [snocZ_castSucc, snocZ_last, h1]
                · intro k
                  dsimp only
                  rw [snocZ_castSucc, snocZ_castSucc] }
        exact ⟨(stateEquivColor hφ D).trans (r2Equiv.trans (stateEquivColor hφ (addR2 D a b)).symm)⟩
      · intro s hs
        obtain ⟨col, hcol, hvalid⟩ := (consistent_iff hφ (addR2 D a b) s).mp hs
        have h1 : col (Fin.last D.numArcs).castSucc =
            2 * col a.castSucc.castSucc - col b.castSucc.castSucc :=
          hvalid ⟨a.castSucc.castSucc, b.castSucc.castSucc, (Fin.last D.numArcs).castSucc⟩
            List.mem_cons_self
        have h2 : col (Fin.last (D.numArcs + 1)) =
            2 * col a.castSucc.castSucc - col (Fin.last D.numArcs).castSucc :=
          hvalid ⟨a.castSucc.castSucc, (Fin.last D.numArcs).castSucc, Fin.last (D.numArcs + 1)⟩
            (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hcol (Fin.last (D.numArcs + 1)), hcol b.castSucc.castSucc, h2, h1, zmod3_inv]
      · let cEquiv :
            {col : Fin (D.numArcs + 3) → ZMod 3 // ColorValid (addR3LHS D a b c) col} ≃
            {col : Fin (D.numArcs + 3) → ZMod 3 // ColorValid (addR3RHS D a b c) col} :=
          { toFun := fun f =>
              let base := fun i : Fin D.numArcs => f.1 i.castSucc.castSucc.castSucc
              let w := 2 * base a - base c
              let y := f.1 (Fin.last (D.numArcs + 1)).castSucc
              let z := f.1 (Fin.last (D.numArcs + 2))
              ⟨snocZ (snocZ (snocZ base w) y) z, by
                intro cr hcr
                have hb : f.1 (Fin.last D.numArcs).castSucc.castSucc =
                    2 * f.1 b.castSucc.castSucc.castSucc - f.1 c.castSucc.castSucc.castSucc :=
                  f.2 ⟨b.castSucc.castSucc.castSucc, c.castSucc.castSucc.castSucc,
                    (Fin.last D.numArcs).castSucc.castSucc⟩ List.mem_cons_self
                have hy : f.1 (Fin.last (D.numArcs + 1)).castSucc =
                    2 * f.1 a.castSucc.castSucc.castSucc - f.1 b.castSucc.castSucc.castSucc :=
                  f.2 ⟨a.castSucc.castSucc.castSucc, b.castSucc.castSucc.castSucc,
                    (Fin.last (D.numArcs + 1)).castSucc⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
                have hz : f.1 (Fin.last (D.numArcs + 2)) =
                    2 * f.1 a.castSucc.castSucc.castSucc -
                      f.1 (Fin.last D.numArcs).castSucc.castSucc :=
                  f.2 ⟨a.castSucc.castSucc.castSucc, (Fin.last D.numArcs).castSucc.castSucc,
                    Fin.last (D.numArcs + 2)⟩
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                change cr ∈ _ :: _ :: _ :: _ at hcr
                rcases List.mem_cons.mp hcr with rfl | hcr
                · simp only [snocZ_castSucc, snocZ_last]; exact hy
                · rcases List.mem_cons.mp hcr with rfl | hcr
                  · simp only [snocZ_castSucc, snocZ_last]; rfl
                  · rcases List.mem_cons.mp hcr with rfl | hcr
                    · simp only [snocZ_castSucc, snocZ_last]
                      dsimp only [y, z, w, base]
                      rw [hz, hy, hb, zmod3_r3]
                    · rcases List.mem_map.mp hcr with ⟨cr₀, hcr₀, rfl⟩
                      simp only [snocZ_castSucc]
                      exact f.2
                        ⟨cr₀.over.castSucc.castSucc.castSucc, cr₀.underIn.castSucc.castSucc.castSucc,
                          cr₀.underOut.castSucc.castSucc.castSucc⟩
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ (List.mem_map_of_mem hcr₀))))⟩
            invFun := fun g =>
              let base := fun i : Fin D.numArcs => g.1 i.castSucc.castSucc.castSucc
              let u := 2 * base b - base c
              let y := g.1 (Fin.last (D.numArcs + 1)).castSucc
              let z := g.1 (Fin.last (D.numArcs + 2))
              ⟨snocZ (snocZ (snocZ base u) y) z, by
                intro cr hcr
                have hy : g.1 (Fin.last (D.numArcs + 1)).castSucc =
                    2 * g.1 a.castSucc.castSucc.castSucc - g.1 b.castSucc.castSucc.castSucc :=
                  g.2 ⟨a.castSucc.castSucc.castSucc, b.castSucc.castSucc.castSucc,
                    (Fin.last (D.numArcs + 1)).castSucc⟩ List.mem_cons_self
                have hw : g.1 (Fin.last D.numArcs).castSucc.castSucc =
                    2 * g.1 a.castSucc.castSucc.castSucc - g.1 c.castSucc.castSucc.castSucc :=
                  g.2 ⟨a.castSucc.castSucc.castSucc, c.castSucc.castSucc.castSucc,
                    (Fin.last D.numArcs).castSucc.castSucc⟩
                    (List.mem_cons_of_mem _ List.mem_cons_self)
                have hz : g.1 (Fin.last (D.numArcs + 2)) =
                    2 * g.1 (Fin.last (D.numArcs + 1)).castSucc -
                      g.1 (Fin.last D.numArcs).castSucc.castSucc :=
                  g.2 ⟨(Fin.last (D.numArcs + 1)).castSucc, (Fin.last D.numArcs).castSucc.castSucc,
                    Fin.last (D.numArcs + 2)⟩
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                change cr ∈ _ :: _ :: _ :: _ at hcr
                rcases List.mem_cons.mp hcr with rfl | hcr
                · simp only [snocZ_castSucc, snocZ_last]; rfl
                · rcases List.mem_cons.mp hcr with rfl | hcr
                  · simp only [snocZ_castSucc, snocZ_last]; exact hy
                  · rcases List.mem_cons.mp hcr with rfl | hcr
                    · simp only [snocZ_castSucc, snocZ_last]
                      dsimp only [z, u, base]
                      rw [hz, hy, hw, zmod3_r3]
                    · rcases List.mem_map.mp hcr with ⟨cr₀, hcr₀, rfl⟩
                      simp only [snocZ_castSucc]
                      exact g.2
                        ⟨cr₀.over.castSucc.castSucc.castSucc, cr₀.underIn.castSucc.castSucc.castSucc,
                          cr₀.underOut.castSucc.castSucc.castSucc⟩
                        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ (List.mem_map_of_mem hcr₀))))⟩
            left_inv := fun f => by
              apply Subtype.ext; funext i
              refine Fin.lastCases ?_ ?_ i
              · simp only [snocZ_last]
              · intro j
                refine Fin.lastCases ?_ ?_ j
                · simp only [snocZ_castSucc, snocZ_last]
                · intro k
                  refine Fin.lastCases ?_ ?_ k
                  · have hb : f.1 (Fin.last D.numArcs).castSucc.castSucc =
                        2 * f.1 b.castSucc.castSucc.castSucc - f.1 c.castSucc.castSucc.castSucc :=
                      f.2 ⟨b.castSucc.castSucc.castSucc, c.castSucc.castSucc.castSucc,
                        (Fin.last D.numArcs).castSucc.castSucc⟩ List.mem_cons_self
                    simp only [snocZ_castSucc, snocZ_last]; exact hb.symm
                  · intro m
                    simp only [snocZ_castSucc]
            right_inv := fun g => by
              apply Subtype.ext; funext i
              refine Fin.lastCases ?_ ?_ i
              · simp only [snocZ_last]
              · intro j
                refine Fin.lastCases ?_ ?_ j
                · simp only [snocZ_castSucc, snocZ_last]
                · intro k
                  refine Fin.lastCases ?_ ?_ k
                  · have hw : g.1 (Fin.last D.numArcs).castSucc.castSucc =
                        2 * g.1 a.castSucc.castSucc.castSucc - g.1 c.castSucc.castSucc.castSucc :=
                      g.2 ⟨a.castSucc.castSucc.castSucc, c.castSucc.castSucc.castSucc,
                        (Fin.last D.numArcs).castSucc.castSucc⟩
                        (List.mem_cons_of_mem _ List.mem_cons_self)
                    simp only [snocZ_castSucc, snocZ_last]; exact hw.symm
                  · intro m
                    simp only [snocZ_castSucc] }
        let e := (stateEquivColor hφ (addR3LHS D a b c)).trans
          (cEquiv.trans (stateEquivColor hφ (addR3RHS D a b c)).symm)
        refine ⟨e, ?_⟩
        intro s
        have hs : ∀ i, s.1 i = encode ((stateEquivColor hφ (addR3LHS D a b c) s).1 i) :=
          fun i => (Classical.choose_spec
            ((consistent_iff hφ (addR3LHS D a b c) s.1).mp s.2)).1 i
        refine ⟨?_, ?_, ?_⟩
        · intro i
          change encode ((cEquiv _).1 i.castSucc.castSucc.castSucc) = s.1 i.castSucc.castSucc.castSucc
          rw [hs i.castSucc.castSucc.castSucc]
          congr 1
          simp only [cEquiv, Equiv.coe_fn_mk, snocZ_castSucc]
        · change encode ((cEquiv _).1 (Fin.last (D.numArcs + 1)).castSucc) =
            s.1 (Fin.last (D.numArcs + 1)).castSucc
          rw [hs (Fin.last (D.numArcs + 1)).castSucc]
          congr 1
          simp only [cEquiv, Equiv.coe_fn_mk, snocZ_castSucc, snocZ_last]
        · change encode ((cEquiv _).1 (Fin.last (D.numArcs + 2))) =
            s.1 (Fin.last (D.numArcs + 2))
          rw [hs (Fin.last (D.numArcs + 2))]
          congr 1
          simp only [cEquiv, Equiv.coe_fn_mk, snocZ_last]

import OMAStatements.S_mo_363065
import Mathlib

open OMA.S_mo_363065 VectorField

private theorem N_eq_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {J : E → E →L[ℝ] E} (hU : IsOpen U) (hJ : DifferentiableOn ℝ J U)
    {x : E} (hx : x ∈ U) (a b : E) :
    N J x a b = J x (fderiv ℝ J x a b - fderiv ℝ J x b a) -
      (fderiv ℝ J x (J x a) b - fderiv ℝ J x (J x b) a) := by
  have hJd : DifferentiableAt ℝ J x := hJ.differentiableAt (hU.mem_nhds hx)
  have hf_eval : ∀ c w : E, fderiv ℝ (fun y => J y c) x w = fderiv ℝ J x w c := fun c w => by
    have hd : HasFDerivAt (fun y => J y c)
        ((ContinuousLinearMap.apply ℝ E c).comp (fderiv ℝ J x)) x :=
      (ContinuousLinearMap.apply ℝ E c).hasFDerivAt.comp x hJd.hasFDerivAt
    rw [hd.fderiv]; rfl
  have hf_const : ∀ c w : E, fderiv ℝ (fun _ : E => c) x w = 0 := fun c w => by
    simp [fderiv_const]
  simp only [N, lieBracket, hf_eval, hf_const, sub_zero, zero_sub, map_neg, map_sub]
  abel

private theorem omega_swap01 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : E [⋀^Fin 3]→L[ℝ] ℂ) (p q r : E) :
    ω ![q, p, r] = -ω ![p, q, r] := by
  have hswap := ω.map_swap (v := ![p, q, r]) (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide)
  have heq : (![p, q, r] : Fin 3 → E) ∘ Equiv.swap (0 : Fin 3) 1 = ![q, p, r] := by
    ext i; fin_cases i <;> rfl
  rwa [heq] at hswap

private theorem omega_slot1_J {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J0 : E →L[ℝ] E} {ω : E [⋀^Fin 3]→L[ℝ] ℂ}
    (hω : ∀ a b c, ω ![J0 a, b, c] = Complex.I * ω ![a, b, c]) (a b c : E) :
    ω ![a, J0 b, c] = Complex.I * ω ![a, b, c] := by
  rw [omega_swap01 ω (J0 b) a c, hω b a c, omega_swap01 ω b a c]
  ring

private theorem omega_slot2_J {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J0 : E →L[ℝ] E} {ω : E [⋀^Fin 3]→L[ℝ] ℂ}
    (hω : ∀ a b c, ω ![J0 a, b, c] = Complex.I * ω ![a, b, c]) (a b c : E) :
    ω ![a, b, J0 c] = Complex.I * ω ![a, b, c] := by
  have hsw : ∀ p q r : E, ω ![p, q, r] = -ω ![r, q, p] := fun p q r => by
    have h := ω.map_swap (v := ![r, q, p]) (i := (0 : Fin 3)) (j := (2 : Fin 3)) (by decide)
    have heq : (![r, q, p] : Fin 3 → E) ∘ Equiv.swap (0 : Fin 3) 2 = ![p, q, r] := by
      ext i; fin_cases i <;> rfl
    rwa [heq] at h
  rw [hsw a b (J0 c), hω c b a, hsw a b c]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_363065.main := by
  intro E _ _ U J Ω hU hJ hΩ hJsq hΩtype
  let evalAlt (v : Fin 3 → E) : (E [⋀^Fin 3]→L[ℝ] ℂ) →L[ℝ] ℂ :=
    (LinearMap.mk (AddHom.mk (fun ω : E [⋀^Fin 3]→L[ℝ] ℂ => ω v) (fun _ _ => rfl)) (fun _ _ => rfl)).mkContinuous
      (∏ i : Fin 3, ‖v i‖) (fun ω => by simpa [mul_comm] using ω.le_opNorm v)
  have hDΩ_eval : ∀ {x : E}, x ∈ U → ∀ (v : Fin 3 → E) (w : E),
      fderiv ℝ (fun y => Ω y v) x w = fderiv ℝ Ω x w v := by
    intro x hx v w
    have hΩd : DifferentiableAt ℝ Ω x := hΩ.differentiableAt (hU.mem_nhds hx)
    have hd : HasFDerivAt (fun y => Ω y v) ((evalAlt v).comp (fderiv ℝ Ω x)) x :=
      (evalAlt v).hasFDerivAt.comp x hΩd.hasFDerivAt
    rw [hd.fderiv]; rfl
  have hdiff_type : ∀ {x : E}, x ∈ U → ∀ (w p q r : E),
      fderiv ℝ Ω x w ![J x p, q, r] + Ω x ![fderiv ℝ J x w p, q, r] =
        Complex.I * fderiv ℝ Ω x w ![p, q, r] := by
    intro x hx w p q r
    have hJd : DifferentiableAt ℝ J x := hJ.differentiableAt (hU.mem_nhds hx)
    have hΩd : DifferentiableAt ℝ Ω x := hΩ.differentiableAt (hU.mem_nhds hx)
    let B : (E [⋀^Fin 3]→L[ℝ] ℂ) →L[ℝ] E →L[ℝ] ℂ :=
      (LinearMap.mk₂ ℝ (fun (ω : E [⋀^Fin 3]→L[ℝ] ℂ) (e : E) => ω ![e, q, r])
        (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun ω e₁ e₂ => by
          have hu : ∀ e : E, Function.update (![0, q, r] : Fin 3 → E) 0 e = ![e, q, r] := fun e => by
            ext i; fin_cases i <;> rfl
          simpa only [hu] using ω.map_update_add ![0, q, r] 0 e₁ e₂)
        (fun c ω e => by
          have hu : ∀ e' : E, Function.update (![0, q, r] : Fin 3 → E) 0 e' = ![e', q, r] := fun e' => by
            ext i; fin_cases i <;> rfl
          simpa only [hu] using ω.map_update_smul ![0, q, r] 0 c e)).mkContinuous₂
        (‖q‖ * ‖r‖) (fun ω e => by
          calc ‖ω ![e, q, r]‖
              ≤ ‖ω‖ * ∏ i : Fin 3, ‖(![e, q, r] : Fin 3 → E) i‖ := ω.le_opNorm _
            _ = ‖q‖ * ‖r‖ * ‖ω‖ * ‖e‖ := by simp [Fin.prod_univ_three]; ring)
    have h1 : HasFDerivAt (fun y => J y p)
        ((ContinuousLinearMap.apply ℝ E p).comp (fderiv ℝ J x)) x :=
      (ContinuousLinearMap.apply ℝ E p).hasFDerivAt.comp x hJd.hasFDerivAt
    have hlin : HasFDerivAt (fun y => Ω y ![J y p, q, r])
        ((B (Ω x)).comp ((ContinuousLinearMap.apply ℝ E p).comp (fderiv ℝ J x)) +
          ((B.comp (fderiv ℝ Ω x)).flip (J x p))) x :=
      (B.hasFDerivAt.comp x hΩd.hasFDerivAt).clm_apply h1
    have hev : (fun y => Ω y ![J y p, q, r]) =ᶠ[nhds x] (fun y => Complex.I * Ω y ![p, q, r]) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hΩtype y hy p q r
    have hrhs : HasFDerivAt (fun y => Complex.I * Ω y ![p, q, r])
        (Complex.I • ((evalAlt ![p, q, r]).comp (fderiv ℝ Ω x))) x :=
      (evalAlt ![p, q, r]).hasFDerivAt.comp x hΩd.hasFDerivAt |>.const_smul Complex.I
    have hfeq := congrArg (fun L : E →L[ℝ] ℂ => L w) ((hlin.congr_of_eventuallyEq hev.symm).unique hrhs)
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.smul_apply] at hfeq
    change Ω x ![fderiv ℝ J x w p, q, r] + fderiv ℝ Ω x w ![J x p, q, r] =
      Complex.I * fderiv ℝ Ω x w ![p, q, r] at hfeq
    rw [add_comm] at hfeq
    exact hfeq
  have hpart1 : ∀ x ∈ U, ∀ a b u v, dbar Ω J x a b u v = -Ω x ![N J x a b, u, v] := by
    intro x hx a b u v
    have hΩd : DifferentiableAt ℝ Ω x := hΩ.differentiableAt (hU.mem_nhds hx)
    have hdΩ : ∀ p q r s : E,
        extDeriv Ω x ![p, q, r, s] =
          fderiv ℝ Ω x p ![q, r, s] - fderiv ℝ Ω x q ![p, r, s] +
          fderiv ℝ Ω x r ![p, q, s] - fderiv ℝ Ω x s ![p, q, r] := by
      intro p q r s
      rw [extDeriv_apply hΩd, Fin.sum_univ_four]
      have h0 : Fin.removeNth (0 : Fin 4) ![p, q, r, s] = ![q, r, s] := by ext i; fin_cases i <;> rfl
      have h1 : Fin.removeNth (1 : Fin 4) ![p, q, r, s] = ![p, r, s] := by ext i; fin_cases i <;> rfl
      have h2 : Fin.removeNth (2 : Fin 4) ![p, q, r, s] = ![p, q, s] := by ext i; fin_cases i <;> rfl
      have h3 : Fin.removeNth (3 : Fin 4) ![p, q, r, s] = ![p, q, r] := by ext i; fin_cases i <;> rfl
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 from rfl,
        h0, h1, h2, h3, pow_zero, pow_one, one_smul, neg_one_smul,
        show (-1 : ℤ) ^ 2 = 1 by norm_num, show (-1 : ℤ) ^ 3 = -1 by norm_num,
        hDΩ_eval hx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      ring
    have hDswap01 : ∀ w p q r : E, fderiv ℝ Ω x w ![q, p, r] = -fderiv ℝ Ω x w ![p, q, r] :=
      fun w p q r => omega_swap01 (fderiv ℝ Ω x w) p q r
    have hdiff_s0 : ∀ w p q r : E,
        fderiv ℝ Ω x w ![J x p, q, r] = Complex.I * fderiv ℝ Ω x w ![p, q, r] - Ω x ![fderiv ℝ J x w p, q, r] :=
      fun w p q r => by linear_combination hdiff_type hx w p q r
    have hdiff_s1 : ∀ w p q r : E,
        fderiv ℝ Ω x w ![p, J x q, r] = Complex.I * fderiv ℝ Ω x w ![p, q, r] - Ω x ![p, fderiv ℝ J x w q, r] := by
      intro w p q r
      rw [hDswap01 w (J x q) p r, hdiff_s0 w q p r, hDswap01 w q p r,
          omega_swap01 (Ω x) (fderiv ℝ J x w q) p r]
      ring
    have hvan : ∀ w p q r : E,
        fderiv ℝ Ω x w ![p, q, r] + Complex.I * fderiv ℝ Ω x w ![J x p, q, r] +
          Complex.I * fderiv ℝ Ω x w ![p, J x q, r] - fderiv ℝ Ω x w ![J x p, J x q, r] = 0 := by
      intro w p q r
      rw [hdiff_s0 w p (J x q) r, hdiff_s0 w p q r, hdiff_s1 w p q r,
          omega_slot1_J (hΩtype x hx) (fderiv ℝ J x w p) q r]
      ring_nf; simp only [Complex.I_sq]; ring
    have hpair : ∀ w p : E,
        fderiv ℝ Ω x w ![p, u, v] + Complex.I * fderiv ℝ Ω x w ![J x p, u, v] =
          -Complex.I * Ω x ![fderiv ℝ J x w p, u, v] := by
      intro w p
      rw [hdiff_s0 w p u v]
      ring_nf; simp only [Complex.I_sq]; ring
    rw [dbar, hdΩ a b u v, hdΩ (J x a) b u v, hdΩ a (J x b) u v, hdΩ (J x a) (J x b) u v]
    have hre :
        (fderiv ℝ Ω x a ![b, u, v] - fderiv ℝ Ω x b ![a, u, v] +
          fderiv ℝ Ω x u ![a, b, v] - fderiv ℝ Ω x v ![a, b, u]) +
        Complex.I * (fderiv ℝ Ω x (J x a) ![b, u, v] - fderiv ℝ Ω x b ![J x a, u, v] +
          fderiv ℝ Ω x u ![J x a, b, v] - fderiv ℝ Ω x v ![J x a, b, u]) +
        Complex.I * (fderiv ℝ Ω x a ![J x b, u, v] - fderiv ℝ Ω x (J x b) ![a, u, v] +
          fderiv ℝ Ω x u ![a, J x b, v] - fderiv ℝ Ω x v ![a, J x b, u]) -
        (fderiv ℝ Ω x (J x a) ![J x b, u, v] - fderiv ℝ Ω x (J x b) ![J x a, u, v] +
          fderiv ℝ Ω x u ![J x a, J x b, v] - fderiv ℝ Ω x v ![J x a, J x b, u]) =
        (fderiv ℝ Ω x a ![b, u, v] + Complex.I * fderiv ℝ Ω x a ![J x b, u, v]) +
        Complex.I * (fderiv ℝ Ω x (J x a) ![b, u, v] + Complex.I * fderiv ℝ Ω x (J x a) ![J x b, u, v]) -
        (fderiv ℝ Ω x b ![a, u, v] + Complex.I * fderiv ℝ Ω x b ![J x a, u, v]) -
        Complex.I * (fderiv ℝ Ω x (J x b) ![a, u, v] + Complex.I * fderiv ℝ Ω x (J x b) ![J x a, u, v]) +
        (fderiv ℝ Ω x u ![a, b, v] + Complex.I * fderiv ℝ Ω x u ![J x a, b, v] +
          Complex.I * fderiv ℝ Ω x u ![a, J x b, v] - fderiv ℝ Ω x u ![J x a, J x b, v]) -
        (fderiv ℝ Ω x v ![a, b, u] + Complex.I * fderiv ℝ Ω x v ![J x a, b, u] +
          Complex.I * fderiv ℝ Ω x v ![a, J x b, u] - fderiv ℝ Ω x v ![J x a, J x b, u]) := by
      ring_nf; simp only [Complex.I_sq]; ring
    rw [hre, hvan u a b v, hvan v a b u, hpair a b, hpair (J x a) b, hpair b a, hpair (J x b) a]
    rw [N_eq_fderiv hU hJ hx a b]
    have hΩlin : ∀ e₁ e₂ e₃ e₄ : E,
        Ω x ![J x (e₁ - e₂) - (e₃ - e₄), u, v] =
          Complex.I * Ω x ![e₁, u, v] - Complex.I * Ω x ![e₂, u, v] -
          Ω x ![e₃, u, v] + Ω x ![e₄, u, v] := by
      intro e₁ e₂ e₃ e₄
      have hadd : ∀ p q : E, Ω x ![p + q, u, v] = Ω x ![p, u, v] + Ω x ![q, u, v] := fun p q => by
        have hu : ∀ e : E, Function.update (![0, u, v] : Fin 3 → E) 0 e = ![e, u, v] := fun e => by
          ext i; fin_cases i <;> rfl
        simpa only [hu] using (Ω x).map_update_add ![0, u, v] 0 p q
      have hsub : ∀ p q : E, Ω x ![p - q, u, v] = Ω x ![p, u, v] - Ω x ![q, u, v] := fun p q => by
        have hu : ∀ e : E, Function.update (![0, u, v] : Fin 3 → E) 0 e = ![e, u, v] := fun e => by
          ext i; fin_cases i <;> rfl
        simpa only [hu] using (Ω x).map_update_sub ![0, u, v] 0 p q
      rw [hsub, map_sub, hsub, hsub, hΩtype x hx, hΩtype x hx]
      ring
    rw [hΩlin]
    ring_nf; simp only [Complex.I_sq]; ring
  have hpart2 : ∀ x ∈ U, (∀ a, (∀ u v, Ω x ![a, u, v] = 0) → a = 0) →
      ((∀ a b, N J x a b = 0) ↔ ∀ a b u v, dbar Ω J x a b u v = 0) := by
    intro x hx hnd
    constructor
    · intro hN a b u v
      rw [hpart1 x hx a b u v, hN a b]
      have h0 : Ω x ![0, u, v] = 0 := by
        have hu : Function.update (![0, u, v] : Fin 3 → E) 0 0 = ![0, u, v] := by
          ext i; fin_cases i <;> rfl
        simpa only [hu] using (Ω x).map_update_zero ![0, u, v] 0
      rw [h0, neg_zero]
    · intro hd a b
      refine hnd _ fun u v => ?_
      have := hd a b u v
      rw [hpart1 x hx a b u v] at this
      exact neg_eq_zero.mp this
  refine ⟨hpart1, hpart2, ?_, ?_⟩
  · intro hnd hd x hx a b
    exact (hpart2 x hx (hnd x hx)).mpr (fun a' b' u v => by simp [dbar, hd x hx]) a b
  · intro x hx a b
    have hJd : DifferentiableAt ℝ J x := hJ.differentiableAt (hU.mem_nhds hx)
    have hDJ_anti : ∀ w p : E, fderiv ℝ J x w (J x p) = -J x (fderiv ℝ J x w p) := by
      intro w p
      have hev : (fun y => J y (J y p)) =ᶠ[nhds x] (fun _ => -p) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact hJsq y hy p
      have h1 : HasFDerivAt (fun y => J y p)
          ((ContinuousLinearMap.apply ℝ E p).comp (fderiv ℝ J x)) x :=
        (ContinuousLinearMap.apply ℝ E p).hasFDerivAt.comp x hJd.hasFDerivAt
      have h2 : HasFDerivAt (fun y => J y (J y p))
          ((J x).comp ((ContinuousLinearMap.apply ℝ E p).comp (fderiv ℝ J x)) +
            (fderiv ℝ J x).flip (J x p)) x :=
        hJd.hasFDerivAt.clm_apply h1
      have h0 : fderiv ℝ (fun y => J y (J y p)) x w = 0 := by
        rw [hev.fderiv_eq]; simp
      rw [h2.fderiv] at h0
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at h0
      exact eq_neg_of_add_eq_zero_right h0
    refine ⟨?_, ?_⟩
    · rw [N_eq_fderiv hU hJ hx b a, N_eq_fderiv hU hJ hx a b]
      simp only [map_sub]; abel
    · rw [N_eq_fderiv hU hJ hx (J x a) b, N_eq_fderiv hU hJ hx a b,
          hJsq x hx a, hDJ_anti b a, hDJ_anti (J x b) a]
      simp only [map_sub, map_neg, ContinuousLinearMap.neg_apply, hJsq x hx]
      abel

import OMAStatements.S_mo_473015
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473015.main) := by
  rintro ⟨s₀, u, hper_x, hper_y, hreg, hharm, hmixed⟩
  have hconst_x : ∀ (s x : ℝ), u x 0 s = u 0 0 s := by
    intro s
    rcases hreg s with ⟨hdx, hdxx, hdy, hdyy, hcu, hcux, hcuy, hcuxx, hcuyy⟩
    let v : ℝ → ℝ → ℝ := fun x y => u x y s
    let vx : ℝ → ℝ → ℝ := fun x y => deriv (fun t => v t y) x
    let vy : ℝ → ℝ → ℝ := fun x y => deriv (fun t => v x t) y
    let vxx : ℝ → ℝ → ℝ := fun x y => deriv (fun t => vx t y) x
    let vyy : ℝ → ℝ → ℝ := fun x y => deriv (fun t => vy x t) y
    have hvx_per : ∀ x y : ℝ, vx (x + 1) y = vx x y := by
      intro x y
      have hfun : (fun t => v (t + 1) y) = (fun t => v t y) := funext (fun t => hper_x t y s)
      have hcomp := ((hdx y (x + 1)).hasDerivAt).comp x ((hasDerivAt_id x).add_const (1 : ℝ))
      have hd := hcomp.deriv
      change deriv (fun t => v (t + 1) y) x = vx (x + 1) y * 1 at hd
      rw [mul_one, hfun] at hd
      exact hd.symm
    have hvy_per : ∀ x y : ℝ, vy x (y + 1) = vy x y := by
      intro x y
      have hfun : (fun t => v x (t + 1)) = (fun t => v x t) := funext (fun t => hper_y x t s)
      have hcomp := ((hdy x (y + 1)).hasDerivAt).comp y ((hasDerivAt_id y).add_const (1 : ℝ))
      have hd := hcomp.deriv
      change deriv (fun t => v x (t + 1)) y = vy x (y + 1) * 1 at hd
      rw [mul_one, hfun] at hd
      exact hd.symm
    have hibp_x : ∀ y : ℝ, ∫ x in (0 : ℝ)..1, (vx x y ^ 2 + v x y * vxx x y) = 0 := by
      intro y
      have hderiv : ∀ x : ℝ, HasDerivAt (fun t => v t y * vx t y)
          (vx x y ^ 2 + v x y * vxx x y) x := by
        intro x
        have h1 : HasDerivAt (fun t => v t y) (vx x y) x := (hdx y x).hasDerivAt
        have h2 : HasDerivAt (fun t => vx t y) (vxx x y) x := (hdxx y x).hasDerivAt
        have hmul := h1.mul h2
        rw [← sq] at hmul
        exact hmul
      have hcont_x : Continuous (fun x => vx x y ^ 2 + v x y * vxx x y) :=
        ((hcux.comp (continuous_id.prodMk continuous_const)).pow 2).add
          ((hcu.comp (continuous_id.prodMk continuous_const)).mul
            (hcuxx.comp (continuous_id.prodMk continuous_const)))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
        (hcont_x.intervalIntegrable 0 1)]
      have hv1 : v 1 y = v 0 y := by simpa using hper_x 0 y s
      have hvx1 : vx 1 y = vx 0 y := by simpa using hvx_per 0 y
      rw [hv1, hvx1, sub_self]
    have hibp_y : ∀ x : ℝ, ∫ y in (0 : ℝ)..1, (vy x y ^ 2 + v x y * vyy x y) = 0 := by
      intro x
      have hderiv : ∀ y : ℝ, HasDerivAt (fun t => v x t * vy x t)
          (vy x y ^ 2 + v x y * vyy x y) y := by
        intro y
        have h1 : HasDerivAt (fun t => v x t) (vy x y) y := (hdy x y).hasDerivAt
        have h2 : HasDerivAt (fun t => vy x t) (vyy x y) y := (hdyy x y).hasDerivAt
        have hmul := h1.mul h2
        rw [← sq] at hmul
        exact hmul
      have hcont_y : Continuous (fun y => vy x y ^ 2 + v x y * vyy x y) :=
        ((hcuy.comp (continuous_const.prodMk continuous_id)).pow 2).add
          ((hcu.comp (continuous_const.prodMk continuous_id)).mul
            (hcuyy.comp (continuous_const.prodMk continuous_id)))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y)
        (hcont_y.intervalIntegrable 0 1)]
      have hv1 : v x 1 = v x 0 := by simpa using hper_y x 0 s
      have hvy1 : vy x 1 = vy x 0 := by simpa using hvy_per x 0
      rw [hv1, hvy1, sub_self]
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    have hμ_int : ∀ (F : ℝ × ℝ → ℝ), Continuous F → Integrable F (μ.prod μ) := by
      intro F hF
      have hcomp : IsCompact ((Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 1)) :=
        isCompact_Icc.prod isCompact_Icc
      have hint_Icc : IntegrableOn F ((Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 1))
          (volume.prod volume) := hF.continuousOn.integrableOn_compact hcomp
      have hsub : (Set.Ioc (0 : ℝ) 1) ×ˢ (Set.Ioc (0 : ℝ) 1) ⊆
          (Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 1) :=
        Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
      have hint_Ioc : IntegrableOn F ((Set.Ioc (0 : ℝ) 1) ×ˢ (Set.Ioc (0 : ℝ) 1))
          (volume.prod volume) := hint_Icc.mono_set hsub
      rw [Measure.prod_restrict]
      exact hint_Ioc
    let Fx : ℝ → ℝ → ℝ := fun x y => vx x y ^ 2 + v x y * vxx x y
    let Fy : ℝ → ℝ → ℝ := fun x y => vy x y ^ 2 + v x y * vyy x y
    have hFx_cont : Continuous (Function.uncurry Fx) :=
      (hcux.pow 2).add (hcu.mul hcuxx)
    have hFy_cont : Continuous (Function.uncurry Fy) :=
      (hcuy.pow 2).add (hcu.mul hcuyy)
    have hIx : ∫ x, (∫ y, Fx x y ∂μ) ∂μ = 0 := by
      rw [integral_integral_swap (hμ_int _ hFx_cont)]
      have h0 : ∀ y : ℝ, ∫ x, Fx x y ∂μ = 0 := fun y => by
        rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact hibp_x y
      simp [h0]
    have hIy : ∫ x, (∫ y, Fy x y ∂μ) ∂μ = 0 := by
      have h0 : ∀ x : ℝ, ∫ y, Fy x y ∂μ = 0 := fun x => by
        rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact hibp_y x
      simp [h0]
    have hsum_zero : ∫ x, (∫ y, (vx x y ^ 2 + vy x y ^ 2) ∂μ) ∂μ = 0 := by
      have heq : ∀ x y : ℝ, Fx x y + Fy x y = vx x y ^ 2 + vy x y ^ 2 := by
        intro x y
        have hh : vxx x y + vyy x y = 0 := hharm x y s
        dsimp only [Fx, Fy]
        calc vx x y ^ 2 + v x y * vxx x y + (vy x y ^ 2 + v x y * vyy x y)
            = vx x y ^ 2 + vy x y ^ 2 + v x y * (vxx x y + vyy x y) := by ring
          _ = vx x y ^ 2 + vy x y ^ 2 := by rw [hh, mul_zero, add_zero]
      have hFx_int_y : ∀ x, Integrable (fun y => Fx x y) μ := fun x =>
        (hFx_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
      have hFy_int_y : ∀ x, Integrable (fun y => Fy x y) μ := fun x =>
        (hFy_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
      have hadd_y : ∀ x, (∫ y, (vx x y ^ 2 + vy x y ^ 2) ∂μ) =
          (∫ y, Fx x y ∂μ) + (∫ y, Fy x y ∂μ) := fun x => by
        rw [← integral_add (hFx_int_y x) (hFy_int_y x)]
        congr 1; funext y; exact (heq x y).symm
      have hFx_int_x : Integrable (fun x => ∫ y, Fx x y ∂μ) μ :=
        (hμ_int _ hFx_cont).integral_prod_left
      have hFy_int_x : Integrable (fun x => ∫ y, Fy x y ∂μ) μ :=
        (hμ_int _ hFy_cont).integral_prod_left
      calc ∫ x, (∫ y, (vx x y ^ 2 + vy x y ^ 2) ∂μ) ∂μ
          = ∫ x, ((∫ y, Fx x y ∂μ) + (∫ y, Fy x y ∂μ)) ∂μ := by
              congr 1; funext x; exact hadd_y x
        _ = (∫ x, (∫ y, Fx x y ∂μ) ∂μ) + (∫ x, (∫ y, Fy x y ∂μ) ∂μ) :=
              integral_add hFx_int_x hFy_int_x
        _ = 0 + 0 := by rw [hIx, hIy]
        _ = 0 := add_zero 0
    -- Deduce vx x 0 = 0 for all x ∈ [0, 1]
    have hvx_zero_Icc : ∀ x ∈ Set.Icc (0 : ℝ) 1, vx x 0 = 0 := by
      intro x hx
      by_contra hne
      have hpos_pt : 0 < vx x 0 ^ 2 + vy x 0 ^ 2 := by
        have h1 : 0 < vx x 0 ^ 2 := sq_pos_of_ne_zero hne
        have h2 : 0 ≤ vy x 0 ^ 2 := sq_nonneg _
        linarith
      let G : ℝ → ℝ := fun x' => ∫ y in (0 : ℝ)..1, (vx x' y ^ 2 + vy x' y ^ 2)
      have hG_nonneg : ∀ x' : ℝ, 0 ≤ G x' := fun x' =>
        intervalIntegral.integral_nonneg (by norm_num) (fun y _ => by positivity)
      have hG_pos : 0 < G x := by
        have hcont_y : Continuous (fun y => vx x y ^ 2 + vy x y ^ 2) :=
          ((hcux.comp (continuous_const.prodMk continuous_id)).pow 2).add
            ((hcuy.comp (continuous_const.prodMk continuous_id)).pow 2)
        exact intervalIntegral.integral_pos (by norm_num) hcont_y.continuousOn
          (fun y _ => by positivity) ⟨0, ⟨le_rfl, by norm_num⟩, hpos_pt⟩
      have hG_cont : Continuous G := by
        have hcont_xy : Continuous (fun p : ℝ × ℝ => vx p.1 p.2 ^ 2 + vy p.1 p.2 ^ 2) :=
          (hcux.pow 2).add (hcuy.pow 2)
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          hcont_xy 0 1
      have hI_pos : 0 < ∫ x' in (0 : ℝ)..1, G x' :=
        intervalIntegral.integral_pos (by norm_num) hG_cont.continuousOn
          (fun x' _ => hG_nonneg x') ⟨x, hx, hG_pos⟩
      have hI_eq : (∫ x' in (0 : ℝ)..1, G x') = ∫ x', (∫ y, (vx x' y ^ 2 + vy x' y ^ 2) ∂μ) ∂μ := by
        rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        congr 1
        funext x'
        exact intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)
      rw [hI_eq, hsum_zero] at hI_pos
      exact lt_irrefl 0 hI_pos
    have hvx_zero : ∀ x : ℝ, vx x 0 = 0 := by
      intro x
      have hshift : ∀ (k : ℤ) (t : ℝ), vx (t + k) 0 = vx t 0 := by
        intro k
        induction k using Int.induction_on with
        | zero => intro t; simp
        | succ n ih =>
          intro t
          have heq : t + ((n : ℤ) + 1 : ℤ) = (t + (n : ℤ)) + 1 := by push_cast; ring
          rw [heq, hvx_per, ih]
        | pred n ih =>
          intro t
          have heq : (t + ((-(n : ℤ) - 1 : ℤ) : ℝ)) + 1 = t + ((-(n : ℤ) : ℤ) : ℝ) := by
            push_cast; ring
          rw [← hvx_per, heq, ih]
      have hfrac : x - (⌊x⌋ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨Int.fract_nonneg x, le_of_lt (Int.fract_lt_one x)⟩
      have h0 := hvx_zero_Icc (x - (⌊x⌋ : ℝ)) hfrac
      have hx_eq : (x - (⌊x⌋ : ℝ)) + (⌊x⌋ : ℝ) = x := sub_add_cancel x _
      rw [← hx_eq, hshift ⌊x⌋ (x - (⌊x⌋ : ℝ))]
      exact h0
    intro x
    exact is_const_of_deriv_eq_zero (hdx 0) hvx_zero x 0
  have hfun_eq : (fun x => deriv (fun s => u x 0 s) s₀) =
      (fun _ => deriv (fun s => u 0 0 s) s₀) := by
    funext x
    congr 1
    funext s
    exact hconst_x s x
  rw [hfun_eq, deriv_const] at hmixed
  norm_num at hmixed

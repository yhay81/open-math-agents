import OMAStatements.S_mo_327765
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open OMA.S_mo_327765

namespace OMA.P_mo_327765

theorem fderiv_exp_neg_mul {n : ℕ}
    (u ρ₀ : (Fin n → ℝ) → ℝ) (x v : Fin n → ℝ)
    (hu : DifferentiableAt ℝ u x) (hρ₀ : DifferentiableAt ℝ ρ₀ x) :
    fderiv ℝ (fun y => Real.exp (-u y) * ρ₀ y) x v =
      Real.exp (-u x) * fderiv ℝ ρ₀ x v - Real.exp (-u x) * ρ₀ x * fderiv ℝ u x v := by
  have h1 : HasFDerivAt (fun y => Real.exp (-u y)) (Real.exp (-u x) • (-fderiv ℝ u x)) x :=
    hu.hasFDerivAt.neg.exp
  have h2 : HasFDerivAt (fun y => Real.exp (-u y) * ρ₀ y)
      (Real.exp (-u x) • fderiv ℝ ρ₀ x + ρ₀ x • (Real.exp (-u x) • (-fderiv ℝ u x))) x :=
    h1.mul hρ₀.hasFDerivAt
  rw [h2.fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_neg,
    Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

theorem invariant_iff_cohomological {n : ℕ}
    (X : (Fin n → ℝ) → (Fin n → ℝ)) (ρ₀ u : (Fin n → ℝ) → ℝ)
    (hρ₀ : ∀ x, DifferentiableAt ℝ ρ₀ x) (hpos : ∀ x, 0 < ρ₀ x)
    (hu : ∀ x, DifferentiableAt ℝ u x) :
    IsInvariantDensity (fun x => Real.exp (-u x) * ρ₀ x) X ↔
      ∀ x, fderiv ℝ u x (X x) = volDiv ρ₀ X x := by
  constructor <;> intro h x
  · have hx := h x
    rw [fderiv_exp_neg_mul u ρ₀ x (X x) (hu x) (hρ₀ x)] at hx
    have hρ0 : ρ₀ x ≠ 0 := ne_of_gt (hpos x)
    have hexp : Real.exp (-u x) ≠ 0 := ne_of_gt (Real.exp_pos (-u x))
    have hprod : Real.exp (-u x) * ρ₀ x ≠ 0 := mul_ne_zero hexp hρ0
    have hfac : Real.exp (-u x) * ρ₀ x * (volDiv ρ₀ X x - fderiv ℝ u x (X x)) = 0 := by
      unfold volDiv
      have hdiv : ρ₀ x * (fderiv ℝ ρ₀ x (X x) / ρ₀ x) = fderiv ℝ ρ₀ x (X x) :=
        mul_div_cancel₀ _ hρ0
      calc
        Real.exp (-u x) * ρ₀ x * (fderiv ℝ ρ₀ x (X x) / ρ₀ x + euclidDiv X x - fderiv ℝ u x (X x))
            = Real.exp (-u x) * (ρ₀ x * (fderiv ℝ ρ₀ x (X x) / ρ₀ x)) -
                Real.exp (-u x) * ρ₀ x * fderiv ℝ u x (X x) +
                Real.exp (-u x) * ρ₀ x * euclidDiv X x := by ring
        _ = Real.exp (-u x) * fderiv ℝ ρ₀ x (X x) -
              Real.exp (-u x) * ρ₀ x * fderiv ℝ u x (X x) +
              Real.exp (-u x) * ρ₀ x * euclidDiv X x := by rw [hdiv]
        _ = 0 := hx
    have hsub : volDiv ρ₀ X x - fderiv ℝ u x (X x) = 0 :=
      (mul_eq_zero.mp hfac).resolve_left hprod
    linarith
  · rw [fderiv_exp_neg_mul u ρ₀ x (X x) (hu x) (hρ₀ x), h x]
    unfold volDiv
    have hρ0 : ρ₀ x ≠ 0 := ne_of_gt (hpos x)
    have hdiv : ρ₀ x * (fderiv ℝ ρ₀ x (X x) / ρ₀ x) = fderiv ℝ ρ₀ x (X x) :=
      mul_div_cancel₀ _ hρ0
    calc
      Real.exp (-u x) * fderiv ℝ ρ₀ x (X x) -
          Real.exp (-u x) * ρ₀ x * (fderiv ℝ ρ₀ x (X x) / ρ₀ x + euclidDiv X x) +
          Real.exp (-u x) * ρ₀ x * euclidDiv X x
          = Real.exp (-u x) * fderiv ℝ ρ₀ x (X x) -
              Real.exp (-u x) * (ρ₀ x * (fderiv ℝ ρ₀ x (X x) / ρ₀ x)) := by ring
      _ = 0 := by rw [hdiv, sub_self]

end OMA.P_mo_327765

open OMA.P_mo_327765 in
theorem OMA.solution : type_of% @OMA.S_mo_327765.main := by
  intro n X ρ₀ hρ₀ hpos
  refine ⟨fun u hu => invariant_iff_cohomological X ρ₀ u hρ₀ hpos hu, ?_⟩
  constructor
  · rintro ⟨ρ, hρ_diff, hρ_pos, hρ_inv⟩
    let u : (Fin n → ℝ) → ℝ := fun x => Real.log (ρ₀ x) - Real.log (ρ x)
    have hu_diff : ∀ x, DifferentiableAt ℝ u x := fun x =>
      ((hρ₀ x).log (ne_of_gt (hpos x))).sub ((hρ_diff x).log (ne_of_gt (hρ_pos x)))
    have hEq : (fun x => Real.exp (-u x) * ρ₀ x) = ρ := by
      funext x
      simp only [u, neg_sub, Real.exp_sub]
      rw [Real.exp_log (hρ_pos x), Real.exp_log (hpos x), div_mul_cancel₀ _ (ne_of_gt (hpos x))]
    refine ⟨u, hu_diff, (invariant_iff_cohomological X ρ₀ u hρ₀ hpos hu_diff).mp ?_⟩
    rwa [hEq]
  · rintro ⟨u, hu_diff, hu_eq⟩
    refine ⟨fun x => Real.exp (-u x) * ρ₀ x, ?_, ?_, ?_⟩
    · intro x
      exact (hu_diff x).neg.exp.mul (hρ₀ x)
    · intro x
      exact mul_pos (Real.exp_pos _) (hpos x)
    · exact (invariant_iff_cohomological X ρ₀ u hρ₀ hpos hu_diff).mpr hu_eq

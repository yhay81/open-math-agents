import OMAStatements.S_mo_353839
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Proof of the 1D Liouville integration-by-parts identity:

Let `B(x) = v'(x) * (u(x) / v(x)) * φ(x)`. For every `x ∈ [a, b]` (where `v x > 0`):
1. `B(x) = (1 / 2) * (γ x)⁻¹ * deriv γ x * u x * φ x` since `γ x = (v x)^2` and
   `deriv γ x = 2 * v x * v' x`.
2. `HasDerivAt B (u' x * φ' x + (v'' x / v x) * u x * φ x - γ x * deriv w x * deriv ψ x) x`,
   verified directly by product/quotient differentiation and `field_simp; ring`.
3. Applying the Fundamental Theorem of Calculus (`intervalIntegral.integral_eq_sub_of_hasDerivAt`)
   to `B` on `[a, b]` yields the identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_353839.main := by
  intro a b u u' v v' v'' φ φ' hab hvpos hu hv hv' hφ hu'c hv'c hv''c hφ'c
  dsimp only
  let γ : ℝ → ℝ := fun x => (v x) ^ 2
  let w : ℝ → ℝ := fun x => u x / v x
  let ψ : ℝ → ℝ := fun x => φ x / v x
  let B : ℝ → ℝ := fun x => v' x * w x * φ x
  have hvne : ∀ x ∈ Set.Icc a b, v x ≠ 0 := fun x hx => ne_of_gt (hvpos x hx)
  have hu_cont : ContinuousOn u (Set.Icc a b) := fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v (Set.Icc a b) := fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn φ (Set.Icc a b) := fun x hx => (hφ x hx).continuousAt.continuousWithinAt
  have hderiv_γ : ∀ x ∈ Set.Icc a b, deriv γ x = 2 * v x * v' x := by
    intro x hx
    have hγ_eq : γ = fun t => v t * v t := by
      ext t
      exact sq (v t)
    have h1 : HasDerivAt γ (v' x * v x + v x * v' x) x := by
      rw [hγ_eq]
      exact (hv x hx).mul (hv x hx)
    rw [h1.deriv]
    ring
  have hderiv_w : ∀ x ∈ Set.Icc a b, deriv w x = (u' x * v x - u x * v' x) / (v x) ^ 2 := by
    intro x hx
    exact ((hu x hx).div (hv x hx) (hvne x hx)).deriv
  have hderiv_ψ : ∀ x ∈ Set.Icc a b, deriv ψ x = (φ' x * v x - φ x * v' x) / (v x) ^ 2 := by
    intro x hx
    exact ((hφ x hx).div (hv x hx) (hvne x hx)).deriv
  have hB_eq : ∀ x ∈ Set.Icc a b,
      B x = (1 / 2 : ℝ) * (γ x)⁻¹ * deriv γ x * u x * φ x := by
    intro x hx
    have hne := hvne x hx
    rw [hderiv_γ x hx]
    dsimp only [B, γ, w]
    field_simp [hne]
  have hB_deriv : ∀ x ∈ Set.Icc a b,
      HasDerivAt B
        (u' x * φ' x + (v'' x / v x) * u x * φ x - γ x * deriv w x * deriv ψ x) x := by
    intro x hx
    have hne := hvne x hx
    have hw_d : HasDerivAt w ((u' x * v x - u x * v' x) / (v x) ^ 2) x :=
      (hu x hx).div (hv x hx) hne
    have hB_d : HasDerivAt B
        ((v'' x * w x + v' x * ((u' x * v x - u x * v' x) / (v x) ^ 2)) * φ x +
          (v' x * w x) * φ' x) x :=
      ((hv' x hx).mul hw_d).mul (hφ x hx)
    have heq : (v'' x * w x + v' x * ((u' x * v x - u x * v' x) / (v x) ^ 2)) * φ x +
        (v' x * w x) * φ' x =
        u' x * φ' x + (v'' x / v x) * u x * φ x - γ x * deriv w x * deriv ψ x := by
      rw [hderiv_w x hx, hderiv_ψ x hx]
      dsimp only [γ, w]
      field_simp [hne]
      ring
    rwa [heq] at hB_d
  have hf1_int : IntervalIntegrable (fun x => u' x * φ' x + (v'' x / v x) * u x * φ x)
      MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact (hu'c.mul hφ'c).add (((hv''c.div hv_cont hvne).mul hu_cont).mul hφ_cont)
  have hf2_cont : ContinuousOn (fun x => γ x * deriv w x * deriv ψ x) (Set.Icc a b) := by
    have hEq : Set.EqOn (fun x => γ x * deriv w x * deriv ψ x)
        (fun x => (v x) ^ 2 * ((u' x * v x - u x * v' x) / (v x) ^ 2) *
          ((φ' x * v x - φ x * v' x) / (v x) ^ 2)) (Set.Icc a b) := by
      intro x hx
      dsimp only
      rw [hderiv_w x hx, hderiv_ψ x hx]
    have hcont : ContinuousOn
        (fun x => (v x) ^ 2 * ((u' x * v x - u x * v' x) / (v x) ^ 2) *
          ((φ' x * v x - φ x * v' x) / (v x) ^ 2)) (Set.Icc a b) := by
      have hv2 : ContinuousOn (fun x => (v x) ^ 2) (Set.Icc a b) := hv_cont.pow 2
      have hv2ne : ∀ x ∈ Set.Icc a b, (v x) ^ 2 ≠ 0 := fun x hx => pow_ne_zero 2 (hvne x hx)
      exact (hv2.mul (((hu'c.mul hv_cont).sub (hu_cont.mul hv'c)).div hv2 hv2ne)).mul
        (((hφ'c.mul hv_cont).sub (hφ_cont.mul hv'c)).div hv2 hv2ne)
    exact hcont.congr hEq
  have hf2_int : IntervalIntegrable (fun x => γ x * deriv w x * deriv ψ x)
      MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hf2_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hB_deriv x (by rwa [Set.uIcc_of_le hab] at hx))
    (hf1_int.sub hf2_int)
  rw [intervalIntegral.integral_sub hf1_int hf2_int] at hftc
  rw [hB_eq b ⟨hab, le_rfl⟩, hB_eq a ⟨le_rfl, hab⟩] at hftc
  linarith

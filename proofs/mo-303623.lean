import OMAStatements.S_mo_303623
import Mathlib

open OMA.S_mo_303623

theorem OMA.solution : type_of% @OMA.S_mo_303623.main := by
  intro a b c z
  have hnorm_neg : ∀ u : ℂˣ, Complex.normSq ((-u : ℂˣ) : ℂ) = Complex.normSq (u : ℂ) := fun u => by
    simp [Units.val_neg]
  have hnorm_star : ∀ u : ℂˣ, Complex.normSq ((star u : ℂˣ) : ℂ) = Complex.normSq (u : ℂ) := fun u => by
    change Complex.normSq (star (u : ℂ)) = Complex.normSq (u : ℂ)
    exact Complex.normSq_conj (u : ℂ)
  have hnorm_mul : ∀ u v : ℂˣ, Complex.normSq ((u * v : ℂˣ) : ℂ) =
      Complex.normSq (u : ℂ) * Complex.normSq (v : ℂ) := fun u v => by
    simp [Units.val_mul, Complex.normSq_mul]
  have hstar_neg : ∀ u : ℂˣ, star (-u) = -star u := fun u => by
    ext; change star (-(u : ℂ)) = -(star (u : ℂ)); simp
  have hstar_mul : ∀ u v : ℂˣ, star (u * v) = star u * star v := fun u v => by
    ext; change star ((u : ℂ) * (v : ℂ)) = star (u : ℂ) * star (v : ℂ); simp
  have hstar_star : ∀ u : ℂˣ, star (star u) = u := fun u => by
    ext; exact star_star (u : ℂ)
  have hstar_inv : ∀ u : ℂˣ, star u⁻¹ = (star u)⁻¹ := fun u => by
    apply eq_inv_of_mul_eq_one_left
    rw [← hstar_mul, inv_mul_cancel, star_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases a with ⟨sa, ua⟩; rcases b with ⟨sb, ub⟩; rcases c with ⟨sc, uc⟩
    cases sa <;> cases sb <;> cases sc <;> simp only [WRmul] <;> ext <;>
      simp [hstar_neg, hstar_mul, hstar_star, mul_assoc]
  · rcases a with ⟨sa, ua⟩; cases sa <;> simp [WRmul, WRone]
  · rcases a with ⟨sa, ua⟩; cases sa <;> simp [WRmul, WRone]
  · rcases a with ⟨sa, ua⟩; cases sa <;> simp [WRmul, WRinv, WRone, hstar_neg, hstar_inv, hstar_star]
  · rcases a with ⟨sa, ua⟩; cases sa <;> simp [WRmul, WRinv, WRone, hstar_neg, hstar_inv, hstar_star]
  · simp [WRmul, jElem]
  · simp [WRmul, WRinv, jElem]
  · rcases a with ⟨sa, ua⟩; rcases b with ⟨sb, ub⟩
    cases sa <;> cases sb <;> simp [WRmul, phi]
  · rcases a with ⟨sa, ua⟩
    have hpos : Complex.normSq (ua : ℂ) ≠ 0 := (Complex.normSq_pos.mpr (Units.ne_zero ua)).ne'
    cases sa <;> simp [phi, hpos]
  · intro r hr
    by_cases hpos : 0 < r
    · have hne : (Real.sqrt r : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
      refine ⟨(false, Units.mk0 (Real.sqrt r : ℂ) hne), ?_⟩
      simp [phi, Complex.normSq_ofReal, Real.mul_self_sqrt hpos.le]
    · have hneg : 0 < -r := by linarith [lt_of_le_of_ne (le_of_not_gt hpos) hr]
      have hne : (Real.sqrt (-r) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hneg).ne'
      refine ⟨(true, Units.mk0 (Real.sqrt (-r) : ℂ) hne), ?_⟩
      simp [phi, Complex.normSq_ofReal, Real.mul_self_sqrt hneg.le]
  · rcases a with ⟨sa, ua⟩
    have hpos : 0 < Complex.normSq (ua : ℂ) := Complex.normSq_pos.mpr (Units.ne_zero ua)
    cases sa
    · simp [phi]
    · simp [phi]; linarith

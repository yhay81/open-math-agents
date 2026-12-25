import OMAStatements.S_mo_393994
import Mathlib

open OMA.S_mo_393994

theorem OMA.solution : type_of% @OMA.S_mo_393994.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b u φ hu hφ hdu hdφ hφa hφb
    have hcu : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
    have hcφ : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hφ x).continuousAt
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ => hu x) (fun x _ => hφ x)
      (hdu.intervalIntegrable a b) (hdφ.intervalIntegrable a b)
    rw [hφa, hφb, mul_zero, mul_zero, sub_self] at hibp
    linarith
  · intro F u φ ψ x₀ hu hφ hψ hF hmax hmin
    have hdmax : deriv (fun x => u x - φ x) x₀ = 0 := hmax.deriv_eq_zero
    have hsub1 : deriv (fun x => u x - φ x) x₀ = deriv u x₀ - deriv φ x₀ :=
      deriv_sub hu hφ
    have h1 : deriv φ x₀ = deriv u x₀ := by linarith
    have hdmin : deriv (fun x => u x - ψ x) x₀ = 0 := hmin.deriv_eq_zero
    have hsub2 : deriv (fun x => u x - ψ x) x₀ = deriv u x₀ - deriv ψ x₀ :=
      deriv_sub hu hψ
    have h2 : deriv ψ x₀ = deriv u x₀ := by linarith
    exact ⟨h1, by rw [h1, hF], h2, by rw [h2, hF]⟩
  · intro f c hf
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
      unfold kruzkovEntropy
      have hrew : a • u + b • v - c = a * (u - c) + b * (v - c) := by
        simp only [smul_eq_mul]
        calc a * u + b * v - c = a * u + b * v - (a + b) * c := by rw [hab, one_mul]
          _ = a * (u - c) + b * (v - c) := by ring
      rw [hrew]
      calc |a * (u - c) + b * (v - c)|
          ≤ |a * (u - c)| + |b * (v - c)| := abs_add_le _ _
        _ = a * |u - c| + b * |v - c| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ = a • |u - c| + b • |v - c| := by simp [smul_eq_mul]
    · intro u v
      unfold kruzkovEntropy
      have h := abs_abs_sub_abs_le_abs_sub (u - c) (v - c)
      simpa [sub_sub_sub_cancel_right] using h
    · have heq : kruzkovFlux f c = fun u =>
          if c ≤ u then f u - f c else -(f u - f c) := by
        funext u; unfold kruzkovFlux; split_ifs <;> ring
      rw [heq]
      refine continuous_iff_continuousAt.mpr fun u => ?_
      rcases lt_trichotomy u c with hlt | rfl | hgt
      · have hcongr : (fun x => if c ≤ x then f x - f c else -(f x - f c)) =ᶠ[nhds u]
            (fun x => -(f x - f c)) := by
          filter_upwards [isOpen_Iio.mem_nhds hlt] with x hx
          simp [not_le.mpr (show x < c from hx)]
        exact ((hf.sub continuous_const).neg.continuousAt).congr hcongr.symm
      · rw [Metric.continuousAt_iff]
        intro ε hε
        have hfc : ContinuousAt f u := hf.continuousAt
        rw [Metric.continuousAt_iff] at hfc
        obtain ⟨δ, hδ, hclose⟩ := hfc ε hε
        refine ⟨δ, hδ, fun x hx => ?_⟩
        have hfx := hclose hx
        simp only [Real.dist_eq, le_refl, ↓reduceIte, sub_self, sub_zero] at hfx ⊢
        split_ifs
        · first | exact hfx | (rw [abs_sub_comm]; exact hfx)
        · rw [abs_neg]; first | exact hfx | (rw [abs_sub_comm]; exact hfx)
      · have hcongr : (fun x => if c ≤ x then f x - f c else -(f x - f c)) =ᶠ[nhds u]
            (fun x => f x - f c) := by
          filter_upwards [isOpen_Ioi.mem_nhds hgt] with x hx
          simp [le_of_lt (show c < x from hx)]
        exact ((hf.sub continuous_const).continuousAt).congr hcongr.symm
    · intro u
      unfold kruzkovFlux kruzkovEntropy id
      split_ifs with h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
      · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]; ring

import OMAStatements.S_mo_132990
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_132990.main := by
  open Filter in
  constructor
  · intro lam hlam
    dsimp only
    let G : ℝ → ℝ := fun t => if 0 ≤ t then Real.sin (Real.sqrt lam * t) / Real.sqrt lam else 0
    let G' : ℝ → ℝ := fun t => if 0 ≤ t then Real.cos (Real.sqrt lam * t) else 0
    have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
    have hsq_ne : Real.sqrt lam ≠ 0 := ne_of_gt hsq_pos
    have hsq_sq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt (le_of_lt hlam)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [G]
    · intro t ht
      have hevG : G =ᶠ[nhds t] fun s => Real.sin (Real.sqrt lam * s) / Real.sqrt lam := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        simp only [G, le_of_lt (Set.mem_Ioi.mp hs), ↓reduceIte]
      have hevG' : G' =ᶠ[nhds t] fun s => Real.cos (Real.sqrt lam * s) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        simp only [G', le_of_lt (Set.mem_Ioi.mp hs), ↓reduceIte]
      constructor
      · have hlin : HasDerivAt (fun s => Real.sqrt lam * s) (Real.sqrt lam) t := by
          simpa using (hasDerivAt_id t).const_mul (Real.sqrt lam)
        have hsin : HasDerivAt (fun s => Real.sin (Real.sqrt lam * s))
            (Real.cos (Real.sqrt lam * t) * Real.sqrt lam) t := hlin.sin
        have hdiv : HasDerivAt (fun s => Real.sin (Real.sqrt lam * s) / Real.sqrt lam)
            (Real.cos (Real.sqrt lam * t) * Real.sqrt lam * (Real.sqrt lam)⁻¹) t := by
          simpa [div_eq_mul_inv] using hsin.mul_const (Real.sqrt lam)⁻¹
        have hval : Real.cos (Real.sqrt lam * t) * Real.sqrt lam * (Real.sqrt lam)⁻¹ = G' t := by
          simp only [G', le_of_lt ht, ↓reduceIte]
          field_simp [hsq_ne]
        rw [hval] at hdiv
        exact hdiv.congr_of_eventuallyEq hevG
      · have hlin : HasDerivAt (fun s => Real.sqrt lam * s) (Real.sqrt lam) t := by
          simpa using (hasDerivAt_id t).const_mul (Real.sqrt lam)
        have hcos : HasDerivAt (fun s => Real.cos (Real.sqrt lam * s))
            (-Real.sin (Real.sqrt lam * t) * Real.sqrt lam) t := hlin.cos
        have hval : -Real.sin (Real.sqrt lam * t) * Real.sqrt lam = -lam * G t := by
          simp only [G, le_of_lt ht, ↓reduceIte]
          have hmul : -Real.sin (Real.sqrt lam * t) * Real.sqrt lam * Real.sqrt lam =
              -lam * Real.sin (Real.sqrt lam * t) := by
            calc
              -Real.sin (Real.sqrt lam * t) * Real.sqrt lam * Real.sqrt lam
                  = -(Real.sqrt lam * Real.sqrt lam) * Real.sin (Real.sqrt lam * t) := by ring
              _ = -lam * Real.sin (Real.sqrt lam * t) := by rw [hsq_sq]
          rw [← mul_div_assoc, eq_div_iff hsq_ne]
          exact hmul
        rw [hval] at hcos
        exact hcos.congr_of_eventuallyEq hevG'
    · intro t ht
      have hevG : G =ᶠ[nhds t] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        have hs' : s < 0 := Set.mem_Iio.mp hs
        simp only [G, show ¬ (0 ≤ s) by linarith, ↓reduceIte]
      have hevG' : G' =ᶠ[nhds t] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        have hs' : s < 0 := Set.mem_Iio.mp hs
        simp only [G', show ¬ (0 ≤ s) by linarith, ↓reduceIte]
      constructor
      · change HasDerivAt G (G' t) t
        have hval : G' t = 0 := by simp [G', show ¬ (0 ≤ t) by linarith]
        rw [hval]
        exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hevG
      · change HasDerivAt G' (-lam * G t) t
        have hval : -lam * G t = 0 := by simp [G, show ¬ (0 ≤ t) by linarith]
        rw [hval]
        exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hevG'
    · have hcont : Continuous (fun s => Real.cos (Real.sqrt lam * s)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      have hlim : Tendsto (fun s => Real.cos (Real.sqrt lam * s))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [G', le_of_lt (Set.mem_Ioi.mp hs), ↓reduceIte]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s < 0 := Set.mem_Iio.mp hs
      simp only [G', show ¬ (0 ≤ s) by linarith, ↓reduceIte]
  · intro lam t ψ ψ' ψ'' hlam hψ hψ'
    have hlin : HasDerivAt (fun s => Real.sqrt lam * s) (Real.sqrt lam) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.sqrt lam)
    refine ⟨?_, ?_, by ring⟩
    · have h1 := hψ.comp t hlin
      simpa [Function.comp_def, mul_comm] using h1
    · have h1 := (hψ'.comp t hlin).const_mul (Real.sqrt lam)
      have hval : Real.sqrt lam * (ψ'' (Real.sqrt lam * t) * Real.sqrt lam) =
          lam * ψ'' (Real.sqrt lam * t) := by
        have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt (le_of_lt hlam)
        calc
          Real.sqrt lam * (ψ'' (Real.sqrt lam * t) * Real.sqrt lam)
              = (Real.sqrt lam * Real.sqrt lam) * ψ'' (Real.sqrt lam * t) := by ring
          _ = lam * ψ'' (Real.sqrt lam * t) := by rw [hsq]
      simpa [Function.comp_def, hval] using h1

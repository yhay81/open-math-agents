import OMAStatements.S_mo_256551
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
Proof of the half-space to whole-space wave equation reduction:
1. By linearity of `HasDerivAt`, `w = σ - τ` satisfies `w_tt = c² w_zz + g` on `z ≥ 0` with
   `w(t, 0) = 0` and zero initial data.
2. For `z > 0` (resp. `z < 0`), `oddExt` and `evenExt` agree on a neighborhood of `z` with
   `h` (resp. `y ↦ ±h(-y)`), so chain-rule differentiation gives the whole-space PDE for `z ≠ 0`.
3. At `z = 0`, `w(t, 0) = 0` for all `t` implies `w_t(t, 0) = 0` and `w_tt(t, 0) = 0`; when
   `g(t, 0) = 0` and `c ≠ 0`, this forces `w_zz(t, 0) = 0`, so both `oddExt w` and `evenExt w_z`
   are differentiable at `z = 0` with derivatives `w_z(t, 0)` and `0` respectively.
-/

namespace OMA.P_mo_256551

open OMA.S_mo_256551

private lemma hasDerivAt_odd_zero {φ : ℝ → ℝ} {d : ℝ} (h0 : φ 0 = 0) (hd : HasDerivAt φ d 0) :
    HasDerivAt (fun y => if 0 ≤ y then φ y else -φ (-y)) d 0 := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds] at hd ⊢
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := hd ε hε
  refine ⟨δ, hδ, fun y hy hdist => ?_⟩
  have hne : y ≠ 0 := hy
  simp only [slope_def_field, le_refl, ↓reduceIte, h0, sub_zero]
  by_cases hpos : 0 ≤ y
  · rw [if_pos hpos]
    simpa [slope_def_field, h0, sub_zero] using hball hne hdist
  · rw [if_neg hpos]
    have hne' : -y ≠ 0 := neg_ne_zero.mpr hne
    have hdist' : dist (-y) 0 < δ := by simpa [Real.dist_eq] using hdist
    have h1 := hball hne' hdist'
    have heq : (-φ (-y)) / y = φ (-y) / (-y) := by ring
    rw [heq]
    simpa [slope_def_field, h0, sub_zero] using h1

private lemma hasDerivAt_even_zero {φ : ℝ → ℝ} (hd : HasDerivAt φ 0 0) :
    HasDerivAt (fun y => if 0 ≤ y then φ y else φ (-y)) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds] at hd ⊢
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := hd ε hε
  refine ⟨δ, hδ, fun y hy hdist => ?_⟩
  have hne : y ≠ 0 := hy
  simp only [slope_def_field, le_refl, ↓reduceIte, sub_zero]
  by_cases hpos : 0 ≤ y
  · rw [if_pos hpos]
    simpa [slope_def_field, sub_zero] using hball hne hdist
  · rw [if_neg hpos]
    have hne' : -y ≠ 0 := neg_ne_zero.mpr hne
    have hdist' : dist (-y) 0 < δ := by simpa [Real.dist_eq] using hdist
    have h1 := hball hne' hdist'
    have heq : dist ((φ (-y) - φ 0) / y) 0 = dist ((φ (-y) - φ 0) / (-y)) 0 := by
      rw [Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, div_neg, abs_neg]
    rw [heq]
    simpa [slope_def_field, sub_zero] using h1

end OMA.P_mo_256551

open OMA.S_mo_256551 OMA.P_mo_256551

theorem OMA.solution : type_of% @OMA.S_mo_256551.main := by
  intro c σ σ_t σ_tt σ_z σ_zz τ τ_t τ_tt τ_z τ_zz f hc
    hσ_t hσ_tt hσ_z hσ_zz hτ_t hτ_tt hτ_z hτ_zz hpde hσ0 hτ0 hbdry
  dsimp only
  let w : ℝ → ℝ → ℝ := fun t z => σ t z - τ t z
  let w_t : ℝ → ℝ → ℝ := fun t z => σ_t t z - τ_t t z
  let w_tt : ℝ → ℝ → ℝ := fun t z => σ_tt t z - τ_tt t z
  let w_z : ℝ → ℝ → ℝ := fun t z => σ_z t z - τ_z t z
  let w_zz : ℝ → ℝ → ℝ := fun t z => σ_zz t z - τ_zz t z
  let g : ℝ → ℝ → ℝ := fun t z => c ^ 2 * τ_zz t z - τ_tt t z
  have hw_t : ∀ t z, 0 ≤ z → HasDerivAt (fun s => w s z) (w_t t z) t :=
    fun t z hz => (hσ_t t z hz).sub (hτ_t t z hz)
  have hw_tt : ∀ t z, 0 ≤ z → HasDerivAt (fun s => w_t s z) (w_tt t z) t :=
    fun t z hz => (hσ_tt t z hz).sub (hτ_tt t z hz)
  have hw_z : ∀ t z, 0 ≤ z → HasDerivAt (fun y => w t y) (w_z t z) z :=
    fun t z hz => (hσ_z t z hz).sub (hτ_z t z hz)
  have hw_zz : ∀ t z, 0 ≤ z → HasDerivAt (fun y => w_z t y) (w_zz t z) z :=
    fun t z hz => (hσ_zz t z hz).sub (hτ_zz t z hz)
  have hw_pde : ∀ t z, 0 ≤ z → w_tt t z = c ^ 2 * w_zz t z + g t z := by
    intro t z hz
    dsimp only [w_tt, w_zz, g]
    rw [hpde t z hz]
    ring
  have hw_zero_bdry : ∀ t, w t 0 = 0 := fun t => by
    dsimp only [w]
    rw [(hbdry t).1, (hbdry t).2, sub_self]
  have hw0 : ∀ z, 0 ≤ z → w 0 z = 0 ∧ w_t 0 z = 0 := fun z hz => by
    dsimp only [w, w_t]
    rw [(hσ0 z hz).1, (hτ0 z hz).1, (hσ0 z hz).2, (hτ0 z hz).2, sub_self]
    exact ⟨rfl, rfl⟩
  have hodd_t : ∀ t z, HasDerivAt (fun s => oddExt w s z) (oddExt w_t t z) t := by
    intro t z
    by_cases hz : 0 ≤ z
    · simp only [oddExt, hz, ↓reduceIte]
      exact hw_t t z hz
    · simp only [oddExt, hz, ↓reduceIte]
      exact (hw_t t (-z) (by linarith)).neg
  have hodd_tt : ∀ t z, HasDerivAt (fun s => oddExt w_t s z) (oddExt w_tt t z) t := by
    intro t z
    by_cases hz : 0 ≤ z
    · simp only [oddExt, hz, ↓reduceIte]
      exact hw_tt t z hz
    · simp only [oddExt, hz, ↓reduceIte]
      exact (hw_tt t (-z) (by linarith)).neg
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t z hz
    simp [oddExt, hz]
  · intro t
    simp only [oddExt, le_refl, ↓reduceIte]
    exact hw_zero_bdry t
  · intro z
    by_cases hz : 0 ≤ z
    · refine ⟨by simp only [oddExt, hz, ↓reduceIte]; exact (hw0 z hz).1, ?_⟩
      have h := hodd_t 0 z
      simpa [oddExt, hz, (hw0 z hz).2] using h
    · have hz' : 0 ≤ -z := by linarith
      refine ⟨by simp only [oddExt, hz, ↓reduceIte]; rw [neg_eq_zero]; exact (hw0 (-z) hz').1, ?_⟩
      have h := hodd_t 0 z
      simp only [oddExt, hz, ↓reduceIte, (hw0 (-z) hz').2, neg_zero] at h ⊢
      exact h
  · intro t z hzne
    refine ⟨hodd_t t z, hodd_tt t z, ?_, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hzne with hlt | hgt
      · have hev : (fun y => oddExt w t y) =ᶠ[nhds z] (fun y => -w t (-y)) := by
          filter_upwards [gt_mem_nhds hlt] with y hy
          simp [oddExt, not_le.mpr hy]
        have hd : HasDerivAt (fun y => -w t (-y)) (w_z t (-z)) z := by
          have h1 : HasDerivAt (fun y => -w t (-y)) (-(w_z t (-z) * -1)) z :=
            ((hw_z t (-z) (by linarith)).comp z (hasDerivAt_neg z)).neg
          rwa [show -(w_z t (-z) * -1) = w_z t (-z) by ring] at h1
        rw [evenExt, if_neg (not_le.mpr hlt)]
        exact hd.congr_of_eventuallyEq hev
      · have hev : (fun y => oddExt w t y) =ᶠ[nhds z] (fun y => w t y) := by
          filter_upwards [lt_mem_nhds hgt] with y hy
          simp [oddExt, le_of_lt hy]
        rw [evenExt, if_pos (le_of_lt hgt)]
        exact (hw_z t z (le_of_lt hgt)).congr_of_eventuallyEq hev
    · rcases lt_or_gt_of_ne hzne with hlt | hgt
      · have hev : (fun y => evenExt w_z t y) =ᶠ[nhds z] (fun y => w_z t (-y)) := by
          filter_upwards [gt_mem_nhds hlt] with y hy
          simp [evenExt, not_le.mpr hy]
        have hd : HasDerivAt (fun y => w_z t (-y)) (-w_zz t (-z)) z := by
          have h1 : HasDerivAt (fun y => w_z t (-y)) (w_zz t (-z) * -1) z :=
            (hw_zz t (-z) (by linarith)).comp z (hasDerivAt_neg z)
          rwa [show w_zz t (-z) * -1 = -w_zz t (-z) by ring] at h1
        rw [oddExt, if_neg (not_le.mpr hlt)]
        exact hd.congr_of_eventuallyEq hev
      · have hev : (fun y => evenExt w_z t y) =ᶠ[nhds z] (fun y => w_z t y) := by
          filter_upwards [lt_mem_nhds hgt] with y hy
          simp [evenExt, le_of_lt hy]
        rw [oddExt, if_pos (le_of_lt hgt)]
        exact (hw_zz t z (le_of_lt hgt)).congr_of_eventuallyEq hev
    · by_cases hz : 0 ≤ z
      · simp only [oddExt, hz, ↓reduceIte]
        exact hw_pde t z hz
      · simp only [oddExt, hz, ↓reduceIte]
        rw [hpde t (-z) (by linarith)]
        ring
  · intro t hgt0
    have hwt0 : ∀ s, w_t s 0 = 0 := by
      intro s
      have h1 := hw_t s 0 le_rfl
      have h2 : HasDerivAt (fun r => w r 0) 0 s := by
        simpa only [hw_zero_bdry] using hasDerivAt_const s (0 : ℝ)
      exact h1.unique h2
    have hwtt0 : w_tt t 0 = 0 := by
      have h1 := hw_tt t 0 le_rfl
      have h2 : HasDerivAt (fun r => w_t r 0) 0 t := by
        simpa only [hwt0] using hasDerivAt_const t (0 : ℝ)
      exact h1.unique h2
    have hwzz0 : w_zz t 0 = 0 := by
      have hp := hw_pde t 0 le_rfl
      have hgt0' : g t 0 = 0 := hgt0
      rw [hwtt0, hgt0', add_zero] at hp
      have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
      exact (mul_eq_zero.mp hp.symm).resolve_left hc2
    refine ⟨?_, ?_, ?_⟩
    · simp only [evenExt, le_rfl, ↓reduceIte]
      exact hasDerivAt_odd_zero (hw_zero_bdry t) (hw_z t 0 le_rfl)
    · have hz0 : HasDerivAt (fun y => w_z t y) 0 0 := by
        simpa [hwzz0] using hw_zz t 0 le_rfl
      exact hasDerivAt_even_zero hz0
    · simp only [oddExt, le_refl, ↓reduceIte, mul_zero, zero_add]
      rw [hgt0]
      exact hwtt0

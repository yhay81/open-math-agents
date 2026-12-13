import OMAStatements.S_mo_347131
import Mathlib.Analysis.Calculus.FDeriv.Const

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_347131.main) := by
  intro hmain
  rcases hmain 2 (by norm_num) (by norm_num) with ⟨C, hC_ne, hC⟩
  let Ω : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ => Set.Ioo (0 : ℝ) 1)
  let u : (Fin 3 → ℝ) → ℝ := fun _ => (1 : ℝ)
  have hdu : ∀ x : Fin 3 → ℝ, fderiv ℝ u x = 0 := fun x => (hasFDerivAt_const (1 : ℝ) x).fderiv
  have hbdry : ∀ x ∈ frontier Ω, fderiv ℝ u x = 0 := fun x _ => hdu x
  have hlap : (fun x : Fin 3 → ℝ =>
      -(∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ u y (Pi.single i 1)) x (Pi.single i 1))) = 0 := by
    funext x
    have hinner : ∀ i : Fin 3, (fun y : Fin 3 → ℝ => fderiv ℝ u y (Pi.single i 1)) =
        fun _ => (0 : ℝ) := by
      intro i
      funext y
      rw [hdu y]
      rfl
    have h0 : fderiv ℝ (fun _ : Fin 3 → ℝ => (0 : ℝ)) x = 0 := (hasFDerivAt_const (0 : ℝ) x).fderiv
    simp [hinner, h0]
  have hest := hC u hbdry
  rw [hlap, eLpNorm_zero, mul_zero] at hest
  have hvol : volume Ω = 1 := by
    dsimp only [Ω]
    rw [volume_pi_pi]
    simp [Real.volume_Ioo]
  have hne : (volume.restrict Ω : Measure (Fin 3 → ℝ)) ≠ 0 := by
    intro hzero
    have h1 : (volume.restrict Ω) Set.univ = 0 := by rw [hzero]; rfl
    rw [Measure.restrict_apply_univ, hvol] at h1
    exact one_ne_zero h1
  have hu_norm : eLpNorm u 2 (volume.restrict Ω) = 1 := by
    dsimp only [u]
    rw [eLpNorm_const (c := (1 : ℝ)) (p := 2) (by norm_num) hne]
    rw [Measure.restrict_apply_univ, hvol]
    simp
  rw [hu_norm] at hest
  exact not_le_of_gt (zero_lt_one : (0 : ENNReal) < 1) hest

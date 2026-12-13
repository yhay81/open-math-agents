import OMAStatements.S_mo_237129
import Mathlib.Analysis.SpecialFunctions.Exponential

private lemma exp_smul_idempotent {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (p : A) (hp : p * p = p) (c : ℂ) :
    NormedSpace.exp (c • p) = 1 + (Complex.exp c - 1) • p := by
  have hp_pow : ∀ k : ℕ, p ^ (k + 1) = p := by
    intro k
    induction k with
    | zero => exact pow_one p
    | succ k ih => rw [pow_succ, ih, hp]
  have hA : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (c • p) ^ n) (NormedSpace.exp (c • p)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • p)
  have hC : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) * c ^ n) (Complex.exp c) := by
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) c
    rw [← Complex.exp_eq_exp_ℂ] at h
    simpa [smul_eq_mul] using h
  have hC1 : HasSum (fun k : ℕ => (((k + 1).factorial : ℂ)⁻¹) * c ^ (k + 1)) (Complex.exp c - 1) := by
    have h := (hasSum_nat_add_iff' (f := fun n : ℕ => ((n.factorial : ℂ)⁻¹) * c ^ n) 1).mpr hC
    simpa using h
  have hP1 : HasSum (fun k : ℕ => (((k + 1).factorial : ℂ)⁻¹ * c ^ (k + 1)) • p)
      ((Complex.exp c - 1) • p) :=
    hC1.smul_const p
  have hA_rhs : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (c • p) ^ n)
      (1 + (Complex.exp c - 1) • p) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
      add_sub_cancel_left]
    have hfun : (fun k : ℕ => (((k + 1).factorial : ℂ)⁻¹) • (c • p) ^ (k + 1)) =
        (fun k : ℕ => (((k + 1).factorial : ℂ)⁻¹ * c ^ (k + 1)) • p) := by
      funext k
      rw [smul_pow, hp_pow k, smul_smul]
    rw [hfun]
    exact hP1
  exact hA.unique hA_rhs

theorem OMA.solution : type_of% @OMA.S_mo_237129.main := by
  intro A _ _ _ _ _ p hp hstar
  dsimp only
  have hform : ∀ t : ℝ,
      NormedSpace.exp ((2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) • p) =
      1 + (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) - 1) • p :=
    fun t => exp_smul_idempotent p hp _
  have hadd : ∀ s t : ℝ,
      NormedSpace.exp ((2 * (Real.pi : ℂ) * Complex.I * ((s + t : ℝ) : ℂ)) • p) =
      NormedSpace.exp ((2 * (Real.pi : ℂ) * Complex.I * (s : ℂ)) • p) *
      NormedSpace.exp ((2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) • p) := by
    intro s t
    rw [hform (s + t), hform s, hform t]
    have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((s + t : ℝ) : ℂ)) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ)) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_smul, hp]
    module
  have h0 : NormedSpace.exp ((2 * (Real.pi : ℂ) * Complex.I * ((0 : ℝ) : ℂ)) • p) = 1 := by
    rw [hform 0]
    simp
  have h1 : NormedSpace.exp ((2 * (Real.pi : ℂ) * Complex.I * ((1 : ℝ) : ℂ)) • p) = 1 := by
    rw [hform 1]
    simp [Complex.exp_two_pi_mul_I]
  refine ⟨hform, hadd, h0, h1, ?_⟩
  intro t
  have hst : star (NormedSpace.exp ((2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) • p)) =
      NormedSpace.exp ((2 * (Real.pi : ℂ) * Complex.I * ((-t : ℝ) : ℂ)) • p) := by
    rw [hform t, hform (-t), star_add, star_one, star_smul, hstar, star_sub, star_one]
    congr 2
    rw [RCLike.star_def, ← Complex.exp_conj]
    congr 1
    simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  rw [hst, ← hadd (-t) t, ← hadd t (-t)]
  simp [h0]

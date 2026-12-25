import OMAStatements.S_mo_488196
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_488196.main := by
  intro p _
  dsimp only
  have hle_G : ∀ (P : Polynomial ℤ_[p]) (i : ℕ),
      ‖P.coeff i‖₊ ≤ P.support.sup (fun j ↦ ‖P.coeff j‖₊) := by
    intro P i
    by_cases hi : i ∈ P.support
    · exact Finset.le_sup (f := fun j ↦ ‖P.coeff j‖₊) hi
    · rw [Polynomial.notMem_support_iff.mp hi, nnnorm_zero]
      exact zero_le
  have hna : ∀ x y : ℤ_[p], ‖x + y‖₊ ≤ max ‖x‖₊ ‖y‖₊ := fun x y ↦ by
    exact_mod_cast PadicInt.nonarchimedean x y
  have hsum_ant : ∀ (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → ℤ_[p]) (c : NNReal),
      (∀ ij ∈ s, ‖F ij‖₊ ≤ c) → ‖∑ ij ∈ s, F ij‖₊ ≤ c := by
    intro s F c
    induction s using Finset.cons_induction with
    | empty => intro _; simp
    | cons a s ha ih =>
      intro hall
      rw [Finset.sum_cons]
      exact le_trans (hna _ _)
        (max_le (hall a (Finset.mem_cons_self a s))
          (ih fun ij hij ↦ hall ij (Finset.mem_cons_of_mem hij)))
  have h1 : (1 : Polynomial ℤ_[p]).support.sup (fun j ↦ ‖(1 : Polynomial ℤ_[p]).coeff j‖₊) = 1 := by
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
    · by_cases hi : i = 0
      · subst hi; simp
      · simp [Polynomial.coeff_one, hi]
    · have h0 := hle_G (1 : Polynomial ℤ_[p]) 0
      simpa only [Polynomial.coeff_one_zero, nnnorm_one] using h0
  refine ⟨by simp, h1, ?_, ?_, ?_⟩
  · intro P
    constructor
    · intro h0
      ext i
      have hle : ‖P.coeff i‖₊ ≤ 0 := h0 ▸ hle_G P i
      have : ‖P.coeff i‖₊ = 0 := le_antisymm hle zero_le
      exact nnnorm_eq_zero.mp this
    · rintro rfl; simp
  · intro P Q
    refine Finset.sup_le fun i _ ↦ ?_
    rw [Polynomial.coeff_add]
    exact le_trans (hna _ _) (max_le_max (hle_G P i) (hle_G Q i))
  · intro P Q
    refine Finset.sup_le fun n _ ↦ ?_
    rw [Polynomial.coeff_mul]
    refine hsum_ant _ _ _ fun ij _ ↦ ?_
    rw [nnnorm_mul]
    exact mul_le_mul' (hle_G P ij.1) (hle_G Q ij.2)

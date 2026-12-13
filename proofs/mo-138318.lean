import OMAStatements.S_mo_138318
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Data.Complex.Basic

theorem OMA.solution : type_of% @OMA.S_mo_138318.main := by
  intro A _ _ _ _ x y hx hy
  dsimp only
  set T : A := x + Complex.I • y
  have hstarT : star T = x - Complex.I • y := by
    simp only [T, star_add, star_smul, hx, hy, Complex.star_def, Complex.conj_I, neg_smul,
      sub_eq_add_neg]
  have hsum : T + star T = (2 : ℂ) • x := by
    rw [hstarT]
    simp only [T, two_smul, add_add_sub_cancel]
  have hdiff : T - star T = (2 * Complex.I) • y := by
    rw [hstarT]
    have h1 : x + Complex.I • y - (x - Complex.I • y) = Complex.I • y + Complex.I • y := by
      rw [sub_sub_eq_add_sub, add_sub_assoc, add_comm (Complex.I • y), ← add_sub_assoc,
        add_assoc, add_sub_cancel_left]
    rw [h1, ← add_smul, two_mul]
  have hx_eq : x = (2 : ℂ)⁻¹ • (T + star T) := by
    rw [hsum, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hy_eq : y = (-(Complex.I / 2)) • (T - star T) := by
    rw [hdiff, smul_smul]
    have h2 : -(Complex.I / 2) * (2 * Complex.I) = 1 := by
      rw [neg_mul, div_mul_eq_mul_div, mul_comm (2 : ℂ) Complex.I, ← mul_assoc,
        Complex.I_mul_I, neg_one_mul]
      norm_num
    rw [h2, one_smul]
  refine ⟨hx_eq, hy_eq, ?_⟩
  apply le_antisymm
  · rw [StarAlgebra.adjoin_le_iff]
    intro z hz
    have hT : T ∈ StarAlgebra.adjoin ℂ ({T} : Set A) :=
      StarAlgebra.subset_adjoin ℂ _ (Set.mem_singleton T)
    have hTs : star T ∈ StarAlgebra.adjoin ℂ ({T} : Set A) := star_mem hT
    rcases hz with rfl | rfl
    · rw [hx_eq]
      exact SMulMemClass.smul_mem _ (add_mem hT hTs)
    · rw [hy_eq]
      exact SMulMemClass.smul_mem _ (sub_mem hT hTs)
  · rw [StarAlgebra.adjoin_le_iff]
    rintro z rfl
    have hx' : x ∈ StarAlgebra.adjoin ℂ ({x, y} : Set A) :=
      StarAlgebra.subset_adjoin ℂ _ (Set.mem_insert x {y})
    have hy' : y ∈ StarAlgebra.adjoin ℂ ({x, y} : Set A) :=
      StarAlgebra.subset_adjoin ℂ _ (Set.mem_insert_of_mem x (Set.mem_singleton y))
    exact add_mem hx' (SMulMemClass.smul_mem _ hy')

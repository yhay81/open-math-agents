import OMAStatements.S_mo_297321
import Mathlib

open OMA.S_mo_297321

theorem OMA.solution : type_of% @OMA.S_mo_297321.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S _ _ r f g h
    refine ⟨?_, ?_, ?_⟩
    · apply Subtype.ext; funext x w
      change ∑ z : S, (∑ y : S, f.1 x y * g.1 y z) * h.1 z w =
        ∑ y : S, f.1 x y * (∑ z : S, g.1 y z * h.1 z w)
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    · apply Subtype.ext; funext x z
      change ∑ y : S, (if x = y then (1 : ℂ) else 0) * f.1 y z = f.1 x z
      simp
    · apply Subtype.ext; funext x z
      change ∑ y : S, f.1 x y * (if y = z then (1 : ℂ) else 0) = f.1 x z
      simp
  · intro S _ r f g
    refine ⟨?_, ?_⟩
    · apply Subtype.ext; funext x y
      exact star_star (f.1 x y)
    · apply Subtype.ext; funext x z
      change star (∑ y : S, f.1 z y * g.1 y x) = ∑ y : S, star (g.1 y x) * star (f.1 z y)
      rw [star_sum]
      apply Finset.sum_congr rfl; intro y _
      exact star_mul _ _
  · intro S _ r f x
    have hdiag : (folMul (folStar f) f).1 x x = ∑ y : S, ((‖f.1 y x‖ ^ 2 : ℝ) : ℂ) := by
      change ∑ y : S, star (f.1 y x) * f.1 y x = ∑ y : S, ((‖f.1 y x‖ ^ 2 : ℝ) : ℂ)
      apply Finset.sum_congr rfl; intro y _
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre : ((folMul (folStar f) f).1 x x).re = ∑ y : S, ‖f.1 y x‖ ^ 2 := by
      rw [hdiag, Complex.re_sum]
      apply Finset.sum_congr rfl; intro y _
      exact Complex.ofReal_re _
    refine ⟨hdiag, ?_, ?_⟩
    · rw [hre]
      exact Finset.sum_nonneg fun y _ => sq_nonneg _
    · rw [hre, Finset.sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg _]
      constructor
      · intro h0 y
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (h0 y (Finset.mem_univ y)))
      · intro h0 y _
        simp [h0 y]
  · intro S _ _ r Sset _ hsat
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro f g
      apply Subtype.ext; funext x z
      change ∑ y : S, f.1 x.1 y * g.1 y z.1 = ∑ y : {w : S // w ∉ Sset}, f.1 x.1 y.1 * g.1 y.1 z.1
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : S => y ∉ Sset)]
      have hbad : ∑ y ∈ Finset.univ.filter (fun y : S => ¬ y ∉ Sset), f.1 x.1 y * g.1 y z.1 = 0 := by
        apply Finset.sum_eq_zero; intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hy
        have hnr : ¬ r.r x.1 y := fun h => x.2 ((hsat x.1 y h).mpr hy)
        rw [f.2 x.1 y hnr, zero_mul]
      rw [hbad, add_zero]
      exact Finset.sum_subtype (Finset.univ.filter (fun y : S => y ∉ Sset))
        (fun y => by simp) (fun y => f.1 x.1 y * g.1 y z.1)
    · apply Subtype.ext; funext x y
      change (if x.1 = y.1 then (1 : ℂ) else 0) = if x = y then 1 else 0
      simp [Subtype.ext_iff]
    · intro f
      apply Subtype.ext; funext x y
      rfl

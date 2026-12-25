import OMAStatements.S_mo_103107
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_103107.main := by
  classical
  intro k G _ _ _ T hT h x
  have hT_zero : ∀ g : G, g ≠ 1 → T g = 0 := by
    intro g hg
    have := hT (fun a => if a = 1 then 0 else 1) g
    simp [hg] at this
    exact this
  have hTlin_eq : ∀ y : MonoidAlgebra k G, OMA.S_mo_103107.Tlin T y = y.coeff 1 * T 1 := by
    intro y
    unfold OMA.S_mo_103107.Tlin
    refine Finset.sum_eq_single 1 (fun g _ hg => by simp [hT_zero g hg]) (by simp)
  have hconj_coeff : ∀ (g : G) (y : MonoidAlgebra k G),
      (MonoidAlgebra.single g (1 : k) * y * MonoidAlgebra.single g⁻¹ (1 : k)).coeff 1 = y.coeff 1 := by
    intro g y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [mul_add, add_mul, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, ha, hb]
    | single a c =>
      simp only [MonoidAlgebra.single_mul_single, one_mul, mul_one, mul_assoc]
      have hiff : g * (a * g⁻¹) = 1 ↔ a = 1 := by
        constructor
        · intro h
          calc a = g⁻¹ * (g * (a * g⁻¹)) * g := by group
            _ = g⁻¹ * 1 * g := by rw [h]
            _ = 1 := by group
        · rintro rfl; group
      rw [MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
      simp [hiff]
  rw [hTlin_eq, hTlin_eq]
  unfold OMA.S_mo_103107.ad OMA.S_mo_103107.eps
  have hcoeff : (∑ g : G, h.coeff g • (MonoidAlgebra.single g (1 : k) * x * MonoidAlgebra.single g⁻¹ 1)).coeff 1 =
      ∑ g : G, h.coeff g * x.coeff 1 := by
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp [hconj_coeff g x]
  rw [hcoeff, ← Finset.sum_mul, mul_assoc]

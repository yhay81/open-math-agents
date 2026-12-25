import OMAStatements.S_mo_420221
import Mathlib

open OMA.S_mo_420221

theorem OMA.solution : type_of% @OMA.S_mo_420221.main := by
  constructor
  · intro A E _ _ _ _ _ X Y covX covY covXY hX hY hXY f s
    constructor
    · unfold curvOp
      rw [hY f s, map_add, hX (Y f) s, hX f (covY s),
          hX f s, map_add, hY (X f) s, hY f (covX s),
          hXY f s, sub_smul, smul_sub, smul_sub]
      abel
    · unfold curvOp
      simp only [LinearMap.neg_apply]
      abel
  · intro n v a hv horth
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s => (∑ i : Fin n, v s i ^ 2) / 2) 0 t := by
      intro t
      have hterm : ∀ i : Fin n,
          HasDerivAt (fun s => v s i ^ 2) (2 * v t i * a t i) t := by
        intro i
        have h : HasDerivAt (fun s => v s i * v s i) (a t i * v t i + v t i * a t i) t :=
          (hv i t).mul (hv i t)
        have hfn : (fun s => v s i ^ 2) = (fun s => v s i * v s i) := by
          funext s; ring
        have hd : 2 * v t i * a t i = a t i * v t i + v t i * a t i := by ring
        rw [hfn, hd]
        exact h
      have hsum : HasDerivAt (fun s => ∑ i : Fin n, v s i ^ 2)
          (∑ i : Fin n, 2 * v t i * a t i) t :=
        HasDerivAt.fun_sum fun i _ => hterm i
      have hzero : (∑ i : Fin n, 2 * v t i * a t i) = 0 := by
        have hfac : (∑ i : Fin n, 2 * v t i * a t i) = 2 * ∑ i : Fin n, v t i * a t i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hfac, horth t, mul_zero]
      rw [hzero] at hsum
      simpa using hsum.div_const 2
    refine ⟨hderiv, ?_⟩
    intro s t
    have hdiff : Differentiable ℝ (fun u => (∑ i : Fin n, v u i ^ 2) / 2) :=
      fun u => (hderiv u).differentiableAt
    exact is_const_of_deriv_eq_zero hdiff (fun u => (hderiv u).deriv) s t

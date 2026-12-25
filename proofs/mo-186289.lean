import OMAStatements.S_mo_186289
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_186289.main := by
  have heval : ∀ (R : Type) [CommRing R] (n d : ℕ) (f : MvPolynomial (Fin n) R),
      f.IsHomogeneous d → ∀ (c : R) (x : Fin n → R),
        MvPolynomial.eval (fun i ↦ c * x i) f = c ^ d * MvPolynomial.eval x f := by
    intro R _ n d f hf c x
    rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hdeg : ∑ i : Fin n, s i = d := by
      have h := hf (MvPolynomial.mem_support_iff.mp hs)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at h
      simpa using h
    have hprod : ∏ i : Fin n, (c * x i) ^ s i =
        c ^ d * ∏ i : Fin n, x i ^ s i := by
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
    rw [hprod]; ring
  refine ⟨heval, ?_⟩
  intro K _ n d f hf
  constructor
  · intro c x hx
    rw [heval K n d f hf c x, hx, mul_zero]
  · intro hd
    have h := heval K n d f hf 0 (fun _ ↦ 1)
    simpa [zero_pow (by omega : d ≠ 0)] using h

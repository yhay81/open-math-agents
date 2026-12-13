import OMAStatements.S_mo_393881
import Mathlib

namespace OMA.P_mo_393881

open OMA.S_mo_393881 MvPolynomial

lemma sum_even_pow_eq_zero_iff {l m : ℕ} (hm : 0 < m) (x : Fin l → ℚ) :
    (∑ i : Fin l, (x i) ^ (2 * m)) = 0 ↔ ∀ i, x i = 0 := by
  constructor
  · intro hsum i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin l)), (0 : ℚ) ≤ (x j) ^ (2 * m) := by
      intro j _
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg (x j)) m
    have hi0 : (x i) ^ (2 * m) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
    exact eq_zero_of_pow_eq_zero hi0
  · intro hx
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hx i, zero_pow (by omega)]

end OMA.P_mo_393881

open OMA.S_mo_393881 OMA.P_mo_393881 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_393881.main := by
  intro n l D _ f hhom ⟨i₀, hi₀⟩ m hm
  let F : MvPolynomial (Fin (n + 1)) ℚ := ∑ i : Fin l, (f i) ^ (2 * m)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro hF0
    have hfun : ∀ a : Fin (n + 1) → ℚ, MvPolynomial.eval a (f i₀) = 0 := by
      intro a
      have hev : MvPolynomial.eval a F = 0 := by rw [hF0, map_zero]
      have hsum : (∑ i : Fin l, (MvPolynomial.eval a (f i)) ^ (2 * m)) = 0 := by
        simpa [F, map_sum, map_pow] using hev
      exact (sum_even_pow_eq_zero_iff hm (fun i => MvPolynomial.eval a (f i))).mp hsum i₀
    apply hi₀
    exact MvPolynomial.funext hfun
  · refine MvPolynomial.IsHomogeneous.sum Finset.univ (fun i => (f i) ^ (2 * m)) (2 * m * D) ?_
    intro i _
    have hpow := (hhom i).pow (2 * m)
    simpa [mul_comm] using hpow
  · intro a
    simp only [rationalZeroLocus, Set.mem_ofPred_eq, F, map_sum, map_pow]
    rw [sum_even_pow_eq_zero_iff hm (fun i => MvPolynomial.eval a (f i))]

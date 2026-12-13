import OMAStatements.S_mo_172502
import Mathlib

namespace OMA.P_mo_172502

open OMA.S_mo_172502 MvPolynomial

lemma rosenlichtProj_isHomogeneous {k : Type*} [CommRing k] {p : ℕ} (hp : 2 < p) (a : k) :
    (rosenlichtProj p a).IsHomogeneous p := by
  unfold rosenlichtProj
  have h1 : (X (1 : Fin 3) ^ p : MvPolynomial (Fin 3) k).IsHomogeneous p := by
    simpa using (isHomogeneous_X k (1 : Fin 3)).pow p
  have h2 : (X (0 : Fin 3) * X (2 : Fin 3) ^ (p - 1) : MvPolynomial (Fin 3) k).IsHomogeneous p := by
    have hx0 : (X (0 : Fin 3) : MvPolynomial (Fin 3) k).IsHomogeneous 1 := isHomogeneous_X k 0
    have hx2 : (X (2 : Fin 3) ^ (p - 1) : MvPolynomial (Fin 3) k).IsHomogeneous (p - 1) := by
      simpa using (isHomogeneous_X k (2 : Fin 3)).pow (p - 1)
    have hmul := hx0.mul hx2
    have hdeg : 1 + (p - 1) = p := by omega
    rwa [hdeg] at hmul
  have h3 : (C a * X (0 : Fin 3) ^ p : MvPolynomial (Fin 3) k).IsHomogeneous p := by
    have hc : (C a : MvPolynomial (Fin 3) k).IsHomogeneous 0 := isHomogeneous_C (Fin 3) a
    have hx0 : (X (0 : Fin 3) ^ p : MvPolynomial (Fin 3) k).IsHomogeneous p := by
      simpa using (isHomogeneous_X k (0 : Fin 3)).pow p
    simpa using hc.mul hx0
  exact (h1.sub h2).add h3

end OMA.P_mo_172502

open OMA.S_mo_172502 OMA.P_mo_172502 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_172502.main := by
  intro p hpFact hp2 k _ hchar a hnotpow
  have hpPrime : p.Prime := hpFact.out
  have hp_pos : 0 < p := by omega
  have hp_odd : Odd p := hpPrime.odd_of_ne_two (by omega)
  refine ⟨rosenlichtProj_isHomogeneous hp2 a, ?_, ?_, ?_⟩
  · intro K _ _
    haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    refine ⟨?_, ?_, ?_⟩
    · simp [rosenlichtAffine, zero_pow (by omega : p ≠ 0)]
    · intro u v hu hv
      simp only [rosenlichtAffine, map_add, map_sub, map_mul, map_pow, eval_X, eval_C,
        Pi.add_apply] at hu hv ⊢
      rw [add_pow_char, add_pow_char]
      linear_combination hu + hv
    · intro u
      have hpd : pderiv (0 : Fin 2) (rosenlichtAffine p (algebraMap k K a)) = -1 := by
        unfold rosenlichtAffine
        simp [map_add, map_sub, pderiv_X, pderiv_C, CharP.cast_eq_zero]
      rw [hpd, map_neg, map_one]
      exact neg_ne_zero.mpr one_ne_zero
  · intro y hy
    simp only [rosenlichtInfChart, map_add, map_sub, map_pow, eval_X, eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hy
    rw [zero_pow (by omega : p - 1 ≠ 0), sub_zero] at hy
    have hneg : (-y) ^ p = a := by
      rw [hp_odd.neg_pow]
      exact eq_of_sub_eq_zero (by linear_combination -hy)
    exact hnotpow (-y) hneg
  · intro K _ _ α hα
    haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    refine ⟨?_, ?_, ?_⟩
    · simp only [rosenlichtInfChart, map_add, map_sub, map_pow, eval_X, eval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [zero_pow (by omega : p - 1 ≠ 0), sub_zero]
      exact hα
    · have hpd0 : pderiv (0 : Fin 2) (rosenlichtInfChart p (algebraMap k K a)) = 0 := by
        unfold rosenlichtInfChart
        simp [map_add, map_sub, pderiv_X, pderiv_C, CharP.cast_eq_zero]
      rw [hpd0, map_zero]
    · have hpd1 : pderiv (1 : Fin 2) (rosenlichtInfChart p (algebraMap k K a)) =
          -((p - 1 : ℕ) • (X 1 ^ (p - 2) : MvPolynomial (Fin 2) K)) := by
        unfold rosenlichtInfChart
        have h1 : (p - 1 : ℕ) - 1 = p - 2 := by omega
        simp [map_add, map_sub, pderiv_X, pderiv_C, pderiv_pow, h1, nsmul_eq_mul]
      rw [hpd1]
      simp [zero_pow (by omega : p - 2 ≠ 0)]

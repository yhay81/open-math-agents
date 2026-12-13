import OMAStatements.S_mo_401171
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

open OMA.S_mo_401171

private lemma matAct_one {A : Type} [CommGroup A] {n : ℕ} (v : Fin n → A) :
    matAct (1 : Matrix (Fin n) (Fin n) ℤ) v = v := by
  funext i
  simp only [matAct, Matrix.one_apply]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma zpow_finset_sum {A : Type} [CommGroup A] {ι : Type} (s : Finset ι)
    (a : A) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, Finset.prod_insert hx, zpow_add, ih]

private lemma matAct_mul {A : Type} [CommGroup A] {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → A) :
    matAct (M * N) v = matAct M (matAct N v) := by
  funext i
  simp only [matAct, Matrix.mul_apply, zpow_finset_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_mul, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_401171.main := by
  intro A _ n
  refine ⟨matAct_one, matAct_mul, ?_, ?_, ?_⟩
  · intro M v w
    funext i
    simp only [matAct, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]
  · intro M
    refine Function.bijective_iff_has_inverse.mpr ⟨matAct (M⁻¹).1, ?_, ?_⟩
    · intro v
      rw [← matAct_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, matAct_one]
    · intro v
      rw [← matAct_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one, matAct_one]
  · intro B M v hv i
    exact B.prod_mem fun j _ => B.zpow_mem (hv j) _

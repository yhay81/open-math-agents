import OMAStatements.S_mo_414720
import Mathlib

open OMA.S_mo_414720

private lemma add_self_borel {k : ℕ} (f : BorelRing k) : f + f = 0 := by
  have h2 : (2 : BorelRing k) = 0 := by
    have hz : (2 : ZMod 2) = 0 := rfl
    rw [show (2 : BorelRing k) = MvPolynomial.C (2 : ZMod 2) by simp [map_ofNat], hz, map_zero]
  calc
    f + f = (2 : BorelRing k) * f := by ring
    _ = 0 := by rw [h2, zero_mul]

private lemma sum_sq_borel {k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → BorelRing k) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    have hmul : 2 * (f a * ∑ i ∈ s, f i) = 0 := by
      simpa [two_mul] using add_self_borel (f a * ∑ i ∈ s, f i)
    calc
      (f a + ∑ i ∈ s, f i) ^ 2 = f a ^ 2 + (∑ i ∈ s, f i) ^ 2 + 2 * (f a * ∑ i ∈ s, f i) := by
        ring
      _ = f a ^ 2 + (∑ i ∈ s, f i) ^ 2 := by rw [hmul, add_zero]

private lemma sqOne_apply {k : ℕ} (f : BorelRing k) :
    sqOne k f = ∑ i : Fin k, (MvPolynomial.X i : BorelRing k) ^ 2 * MvPolynomial.pderiv i f := by
  have hsum : ∀ (s : Finset (Fin k)),
      (∑ i ∈ s, (MvPolynomial.X i : BorelRing k) ^ 2 • MvPolynomial.pderiv i) f =
        ∑ i ∈ s, (MvPolynomial.X i : BorelRing k) ^ 2 * MvPolynomial.pderiv i f := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
        Derivation.smul_apply, smul_eq_mul]
  exact hsum Finset.univ

private lemma sqOne_X {k : ℕ} (j : Fin k) :
    sqOne k (MvPolynomial.X j) = (MvPolynomial.X j : BorelRing k) ^ 2 := by
  rw [sqOne_apply]
  have hsum : ∑ i : Fin k, (MvPolynomial.X i : BorelRing k) ^ 2 *
      MvPolynomial.pderiv i (MvPolynomial.X j) =
      ∑ i : Fin k, if i = j then (MvPolynomial.X i : BorelRing k) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i = j
    · subst h; simp [MvPolynomial.pderiv_X_self]
    · simp [h, MvPolynomial.pderiv_X_of_ne (Ne.symm h)]
  rw [hsum]
  simp

private lemma sqOne_sq {k : ℕ} (f : BorelRing k) : sqOne k (f ^ 2) = 0 := by
  rw [sq, Derivation.leibniz]
  simp only [smul_eq_mul]
  exact add_self_borel _

theorem OMA.solution : type_of% @OMA.S_mo_414720.main := by
  intro k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [totalSq]
  · intro c
    simp only [linearClass, map_sum, map_mul, totalSq, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      MvPolynomial.algebraMap_eq]
    rw [sum_sq_borel]
    calc
      ∑ i : Fin k, MvPolynomial.C (c i) * (MvPolynomial.X i + MvPolynomial.X i ^ 2)
          = ∑ i : Fin k, (MvPolynomial.C (c i) * MvPolynomial.X i +
              (MvPolynomial.C (c i) * MvPolynomial.X i) ^ 2) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hc : c i * c i = c i := by generalize c i = z; fin_cases z; exact mul_zero _; exact one_mul _
            rw [mul_add, mul_pow, sq (MvPolynomial.C (c i)), ← map_mul, hc]
      _ = (∑ i : Fin k, MvPolynomial.C (c i) * MvPolynomial.X i) +
            ∑ i : Fin k, (MvPolynomial.C (c i) * MvPolynomial.X i) ^ 2 :=
            Finset.sum_add_distrib
  · intro f g
    exact map_mul (totalSq k) f g
  · intro c
    simp only [linearClass, map_sum, Derivation.leibniz, smul_eq_mul]
    rw [sum_sq_borel]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hC : sqOne k (MvPolynomial.C (c i)) = 0 := by
      rw [sqOne_apply]; simp
    rw [hC, sqOne_X]
    have hc : c i * c i = c i := by generalize c i = z; fin_cases z; exact mul_zero _; exact one_mul _
    simp only [mul_zero, add_zero]
    rw [mul_pow, sq (MvPolynomial.C (c i)), ← map_mul, hc]
  · intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      have hC : sqOne k (MvPolynomial.C a) = 0 := by
        rw [sqOne_apply]; simp
      rw [hC, map_zero]
    | add p q hp hq =>
      rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p i ih =>
      rw [Derivation.leibniz, map_add]
      simp only [smul_eq_mul]
      rw [Derivation.leibniz, Derivation.leibniz]
      simp only [smul_eq_mul, sqOne_X, sqOne_sq, mul_zero, zero_add, ih]
      rw [mul_comm (sqOne k p) (MvPolynomial.X i ^ 2)]
      exact add_self_borel _
  · simp

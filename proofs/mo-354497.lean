import OMAStatements.S_mo_354497
import Mathlib

open OMA.S_mo_354497

theorem OMA.solution : type_of% @OMA.S_mo_354497.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M φ t0
    refine ⟨?_, ?_⟩
    · intro x y hxy
      obtain ⟨k, h1, h2⟩ := Quotient.exact hxy
      have hk0 : (k : ℝ) = 0 := by linarith
      have hk : k = 0 := Int.cast_eq_zero.mp hk0
      subst hk
      simpa using h1
    · intro x t
      apply Quotient.sound
      refine ⟨-1, by simp, by push_cast; ring⟩
  · intro M φ u htw
    refine ⟨fun s t => ?_, fun x hx => ?_⟩
    · apply Quotient.sound
      refine ⟨-1, ?_, by push_cast; ring⟩
      rw [htw s t]
      simp
    · have h := htw 0 0
      rw [hx 0, hx (0 + 1)] at h
      exact h.symm
  · intro n p v
    refine ⟨?_, fun hp => ?_⟩
    · unfold liouvilleForm stdSymp
      have hskew : ∑ i : Fin n, (v.1 i * p.2 i - v.2 i * p.1 i) =
          -(∑ i : Fin n, (p.1 i * v.2 i - p.2 i * v.1 i)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hskew]; ring
    · have hpos_sum : 0 < ∑ i : Fin n, ((p.1 i) ^ 2 + (p.2 i) ^ 2) := by
        by_contra h
        push Not at h
        have hzero : ∑ i : Fin n, ((p.1 i) ^ 2 + (p.2 i) ^ 2) = 0 :=
          le_antisymm h (Finset.sum_nonneg fun i _ => by positivity)
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).mp hzero
        apply hp
        apply Prod.ext
        · funext i; change p.1 i = 0; nlinarith [hterm i (Finset.mem_univ i)]
        · funext i; change p.2 i = 0; nlinarith [hterm i (Finset.mem_univ i)]
      have heq : ∑ i : Fin n, ((1 / 2 : ℝ) * p.1 i * p.1 i + (1 / 2 : ℝ) * p.2 i * p.2 i) =
          (1 / 2 : ℝ) * ∑ i : Fin n, ((p.1 i) ^ 2 + (p.2 i) ^ 2) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      rw [heq]; linarith
  · intro d A
    constructor
    · intro hdet v hv
      have h0 : (A - 1).mulVec v = 0 := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv, sub_self]
      have h1 := Matrix.eq_zero_of_mulVec_eq_zero hdet h0
      exact h1
    · intro hfix
      by_contra hdet
      obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv0
      exact hv_ne (hfix v hv0)

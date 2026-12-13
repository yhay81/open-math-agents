import OMAStatements.S_mo_308699
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

open OMA.S_mo_308699

private lemma upperTri_inv_of_mul_eq_one {k : Type} [CommRing k] {n : ℕ}
    {g h : Matrix (Fin n) (Fin n) k} (hgh : g * h = 1) (hg : isUpperTri g) :
    isUpperTri h := by
  have aux : ∀ d : ℕ, ∀ i : Fin n, n - 1 - i.val = d → ∀ j : Fin n, j < i → h i j = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i hi
      have hsub : ∀ r : Fin n, i < r → ∀ j : Fin n, j < r → h r j = 0 := fun r hir j hjr =>
        ih (n - 1 - r.val) (by omega) r rfl j hjr
      have hdiag : g i i * h i i = 1 := by
        have h1 : (g * h) i i = 1 := by rw [hgh]; simp
        rw [Matrix.mul_apply] at h1
        rw [Finset.sum_eq_single i] at h1
        · exact h1
        · intro r _ hri
          rcases lt_or_gt_of_ne hri with hlt | hgt
          · rw [hg i r hlt, zero_mul]
          · rw [hsub r hgt i hgt, mul_zero]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      intro j hji
      have h0 : g i i * h i j = 0 := by
        have h1 : (g * h) i j = 0 := by rw [hgh, Matrix.one_apply_ne (ne_of_gt hji)]
        rw [Matrix.mul_apply] at h1
        rw [Finset.sum_eq_single i] at h1
        · exact h1
        · intro r _ hri
          rcases lt_or_gt_of_ne hri with hlt | hgt
          · rw [hg i r hlt, zero_mul]
          · rw [hsub r hgt j (lt_trans hji hgt), mul_zero]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      calc
        h i j = 1 * h i j := (one_mul _).symm
        _ = (h i i * g i i) * h i j := by rw [mul_comm (h i i) (g i i), hdiag]
        _ = h i i * (g i i * h i j) := mul_assoc _ _ _
        _ = 0 := by rw [h0, mul_zero]
  intro i j hji
  exact aux (n - 1 - i.val) i rfl j hji

private lemma hessenberg_mul_upperTri {k : Type} [CommRing k] {n : ℕ}
    {U X V : Matrix (Fin n) (Fin n) k} (hU : isUpperTri U) (hX : isHessenberg X)
    (hV : isUpperTri V) : isHessenberg (U * X * V) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hsj : j < s
  · rw [hV s j hsj, mul_zero]
  · have hsle : s.val ≤ j.val := not_lt.mp hsj
    have hUX : (U * X) i s = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hri : r < i
      · rw [hU i r hri, zero_mul]
      · have hir : i.val ≤ r.val := not_lt.mp hri
        rw [hX r s (by omega), mul_zero]
    rw [hUX, zero_mul]

theorem OMA.solution : type_of% @OMA.S_mo_308699.main := by
  intro k _ n g hg
  have hmul : (g : Matrix (Fin n) (Fin n) k) * ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k) = 1 := by
    exact_mod_cast Units.mul_inv g
  have hinv : isUpperTri ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k) :=
    upperTri_inv_of_mul_eq_one hmul hg
  exact ⟨hinv, fun X hX => hessenberg_mul_upperTri hinv hX hg⟩

import OMAStatements.S_mo_117179
import Mathlib

open OMA.S_mo_117179

theorem OMA.solution : type_of% @OMA.S_mo_117179.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro r m a I hm hsym hnn hbal
    have hid : (∑ i : Fin r, ∑ j : Fin r, a i * a j * I i j) =
        -(∑ i : Fin r, ∑ j : Fin r, m i * m j * (a i / m i - a j / m j) ^ 2 * I i j) / 2 := by
      have hexp : ∀ i j : Fin r,
          m i * m j * (a i / m i - a j / m j) ^ 2 * I i j =
          (a i ^ 2 / m i) * (I i j * m j) + (a j ^ 2 / m j) * (I j i * m i) -
          2 * (a i * a j * I i j) := by
        intro i j
        have hi : m i ≠ 0 := (hm i).ne'
        have hj : m j ≠ 0 := (hm j).ne'
        rw [hsym j i]
        field_simp
        ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hz1 : ∑ i : Fin r, ∑ j : Fin r, (a i ^ 2 / m i) * (I i j * m j) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← Finset.mul_sum, hbal i, mul_zero]
      have hz2 : ∑ i : Fin r, ∑ j : Fin r, (a j ^ 2 / m j) * (I j i * m i) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← Finset.mul_sum, hbal j, mul_zero]
      rw [hz1, hz2]
      simp_rw [← Finset.mul_sum]
      ring
    have hnonpos : (∑ i : Fin r, ∑ j : Fin r, a i * a j * I i j) ≤ 0 := by
      rw [hid]
      have hs_nn : 0 ≤ ∑ i : Fin r, ∑ j : Fin r,
          m i * m j * (a i / m i - a j / m j) ^ 2 * I i j := by
        refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
        by_cases hij : i = j
        · subst hij; simp
        · exact mul_nonneg
            (mul_nonneg (mul_nonneg (hm i).le (hm j).le) (sq_nonneg _))
            (hnn i j hij)
      linarith
    refine ⟨hid, hnonpos, ?_⟩
    intro i ⟨j₀, hj₀ne, hj₀pos⟩
    have hb := hbal i
    rw [← Finset.add_sum_erase Finset.univ (fun j => I i j * m j) (Finset.mem_univ i)] at hb
    have hpos_rest : 0 < ∑ j ∈ Finset.univ.erase i, I i j * m j := by
      refine Finset.sum_pos' ?_ ⟨j₀, Finset.mem_erase.mpr ⟨hj₀ne, Finset.mem_univ _⟩,
        mul_pos hj₀pos (hm j₀)⟩
      intro j hj
      exact mul_nonneg (hnn i j (Finset.mem_erase.mp hj).1.symm) (hm j).le
    have hmul_neg : I i i * m i < 0 := by linarith
    nlinarith [hm i]
  · intro pa E2 EK h hp
    omega
  · intro K2 e k
    refine ⟨by ring, fun f hf => ?_⟩
    have hle : ∀ n : ℕ, f n + n ≤ f 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => have := hf n; omega
    have := hle (f 0 + 1)
    omega

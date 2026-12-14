import OMAStatements.S_mo_226619
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators Matrix
open OMA.S_mo_226619

namespace OMA.P_mo_226619

private lemma one_ne_zero_zmod {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod (n + 1)) ≠ 0 := by
  intro h
  have hdvd : n + 1 ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (n + 1)).1 (by simpa using h)
  have hle : n + 1 ≤ 1 := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma two_ne_zero_zmod {n : ℕ} (hn : 2 ≤ n) : (2 : ZMod (n + 1)) ≠ 0 := by
  intro h
  have hdvd : n + 1 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (n + 1)).1 (by simpa using h)
  have hle : n + 1 ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma affineCartanA_isSymm (n : ℕ) : (affineCartanA n).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, affineCartanA]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := fun h => hij h.symm
    simp only [hij, hji, ↓reduceIte]
    have hiff : (i = j + 1 ∨ i = j - 1) ↔ (j = i + 1 ∨ j = i - 1) := by
      constructor <;> rintro (h | h)
      · right; rw [h, add_sub_cancel_right]
      · left; rw [h, sub_add_cancel]
      · right; rw [h, add_sub_cancel_right]
      · left; rw [h, sub_add_cancel]
    simp [hiff]

private lemma mulVec_affineCartanA {n : ℕ} (hn : 2 ≤ n) (v : ZMod (n + 1) → ℝ)
    (i : ZMod (n + 1)) :
    (affineCartanA n *ᵥ v) i = 2 * v i - v (i + 1) - v (i - 1) := by
  have h1 : (1 : ZMod (n + 1)) ≠ 0 := one_ne_zero_zmod hn
  have h2 : (2 : ZMod (n + 1)) ≠ 0 := two_ne_zero_zmod hn
  have hi1 : i ≠ i + 1 := by
    intro h; exact h1 (by simpa using (congrArg (· - i) h).symm)
  have hi2 : i ≠ i - 1 := by
    intro h; exact h1 (by simpa [sub_eq_add_neg] using congrArg (· - (i - 1)) h)
  have h12 : i + 1 ≠ i - 1 := by
    intro h
    have h' : (i + 1) - (i - 1) = 0 := sub_eq_zero.2 h
    have h2' : (2 : ZMod (n + 1)) = (i + 1) - (i - 1) := by ring
    exact h2 (h2'.trans h')
  rw [Matrix.mulVec, dotProduct]
  have hsum :
      ∑ j : ZMod (n + 1), affineCartanA n i j * v j =
        ∑ j ∈ ({i, i + 1, i - 1} : Finset (ZMod (n + 1))), affineCartanA n i j * v j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rcases hj with ⟨hji, hjp, hjm⟩
    have hij : i ≠ j := fun h => hji h.symm
    simp [affineCartanA, hij, hjp, hjm]
  rw [hsum]
  rw [Finset.sum_insert (by simp [hi1, hi2]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton]
  simp only [affineCartanA, ↓reduceIte, hi1, hi2, true_or, or_true]
  ring

private lemma dotProduct_affineCartanA {n : ℕ} (hn : 2 ≤ n) (v : ZMod (n + 1) → ℝ) :
    dotProduct v (affineCartanA n *ᵥ v) = ∑ i : ZMod (n + 1), (v i - v (i + 1)) ^ 2 := by
  rw [dotProduct]
  simp_rw [mulVec_affineCartanA hn]
  have hs1 : ∑ i : ZMod (n + 1), v (i + 1) ^ 2 = ∑ i : ZMod (n + 1), v i ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod (n + 1))) (fun i => v i ^ 2)
  have hs2 : ∑ i : ZMod (n + 1), v (i + 1) * v i = ∑ i : ZMod (n + 1), v i * v (i - 1) := by
    have h := Equiv.sum_comp (Equiv.addRight (1 : ZMod (n + 1))) (fun i => v i * v (i - 1))
    simpa [add_sub_cancel_right] using h
  have hL :
      ∑ i : ZMod (n + 1), v i * (2 * v i - v (i + 1) - v (i - 1)) =
        2 * (∑ i : ZMod (n + 1), v i ^ 2) - (∑ i : ZMod (n + 1), v i * v (i + 1)) -
          (∑ i : ZMod (n + 1), v i * v (i - 1)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hR :
      ∑ i : ZMod (n + 1), (v i - v (i + 1)) ^ 2 =
        (∑ i : ZMod (n + 1), v i ^ 2) - 2 * (∑ i : ZMod (n + 1), v i * v (i + 1)) +
          (∑ i : ZMod (n + 1), v (i + 1) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hcomm : ∑ i : ZMod (n + 1), v (i + 1) * v i = ∑ i : ZMod (n + 1), v i * v (i + 1) :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hL, hR, hs1, ← hs2, hcomm]
  ring

private lemma ker_affineCartanA {n : ℕ} (hn : 2 ≤ n) :
    LinearMap.ker (Matrix.toLin' (affineCartanA n)) =
      Submodule.span ℝ ({fun _ => (1 : ℝ)} : Set (ZMod (n + 1) → ℝ)) := by
  ext v
  simp only [LinearMap.mem_ker, Matrix.toLin'_apply, Submodule.mem_span_singleton]
  constructor
  · intro hv
    have hdot : ∑ i : ZMod (n + 1), (v i - v (i + 1)) ^ 2 = 0 := by
      rw [← dotProduct_affineCartanA hn, hv, dotProduct_zero]
    have hstep : ∀ i : ZMod (n + 1), v i = v (i + 1) := by
      intro i
      have hsq : (v i - v (i + 1)) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 hdot i (Finset.mem_univ i)
      linarith [sq_eq_zero_iff.1 hsq]
    have hnat : ∀ k : ℕ, v (k : ZMod (n + 1)) = v 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, ← hstep (k : ZMod (n + 1)), ih]
    refine ⟨v 0, ?_⟩
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    have hi : ((i.val : ℕ) : ZMod (n + 1)) = i := ZMod.natCast_zmod_val i
    rw [← hi, hnat i.val]
  · rintro ⟨c, rfl⟩
    funext i
    rw [mulVec_affineCartanA hn]
    simp only [Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply]
    ring

end OMA.P_mo_226619

theorem OMA.solution : type_of% @OMA.S_mo_226619.main := by
  intro n hn
  refine ⟨OMA.P_mo_226619.affineCartanA_isSymm n, ?_, OMA.P_mo_226619.ker_affineCartanA hn, ?_⟩
  · intro v
    rw [OMA.P_mo_226619.dotProduct_affineCartanA hn]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · rw [OMA.P_mo_226619.ker_affineCartanA hn]
    refine finrank_span_singleton ?_
    intro h
    have h0 := congr_fun h 0
    norm_num at h0

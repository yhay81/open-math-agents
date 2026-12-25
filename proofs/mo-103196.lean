import OMAStatements.S_mo_103196
import Mathlib

open OMA.S_mo_103196 Polynomial

private lemma card_support_finset_sum {s : Finset ℕ} (hs : s.Nonempty) :
    (∑ i ∈ s, (X ^ i : (ZMod 2)[X])).support = s := by
  ext k
  rw [Polynomial.mem_support_iff, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_X_pow]
  by_cases hk : k ∈ s
  · rw [Finset.sum_eq_single k (fun b _ hbk => if_neg hbk.symm) (fun h => absurd hk h), if_pos rfl]
    exact ⟨fun _ => hk, fun _ => one_ne_zero⟩
  · rw [Finset.sum_eq_zero (fun b hb => if_neg (fun h => hk (by rwa [← h] at hb)))]
    exact ⟨fun h => absurd rfl h, fun h => absurd h hk⟩

theorem OMA.solution : type_of% @OMA.S_mo_103196.main := by
  intro N hN
  refine ⟨?_, ?_⟩
  · intro hz
    have := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) hz
    simp at this
  · have h2 : (2 : (ZMod 2)[X]) = 0 := by
      have : (2 : ZMod 2) = 0 := rfl
      rw [← map_ofNat (Polynomial.C : ZMod 2 →+* (ZMod 2)[X]) 2, this, map_zero]
    have hfp : f N * (X + 1) = X ^ (N + 1) + X ^ N + X ^ 4 + 1 := by
      unfold f
      have hexp : (X ^ N + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]) * (X + 1) =
          X ^ (N + 1) + X ^ N + X ^ 4 + 1 + 2 * (X ^ 3 + X ^ 2 + X) := by ring
      rw [hexp, h2, zero_mul, add_zero]
    have hgp : g N * (X + 1) = X ^ (N + 1) + X ^ N + X ^ 5 + 1 := by
      unfold g
      have hexp : (X ^ N + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]) * (X + 1) =
          X ^ (N + 1) + X ^ N + X ^ 5 + 1 + 2 * (X ^ 4 + X ^ 3 + X ^ 2 + X) := by ring
      rw [hexp, h2, zero_mul, add_zero]
    have hsum_eq : ∀ s : Finset ℕ, s.Nonempty →
        weight (∑ i ∈ s, (X ^ i : (ZMod 2)[X])) = s.card := by
      intro s hs; unfold weight; rw [card_support_finset_sum hs]
    have hN0 : N ≠ 0 := by omega
    have hN1 : N ≠ 1 := by omega
    have hN2 : N ≠ 2 := by omega
    have hN3 : N ≠ 3 := by omega
    have hN4 : N ≠ 4 := by omega
    have hN5 : N ≠ 5 := by omega
    have hN10 : N + 1 ≠ 0 := by omega
    have hN14 : N + 1 ≠ 4 := by omega
    have hN15 : N + 1 ≠ 5 := by omega
    have hN1N : N + 1 ≠ N := by omega
    have hf_eq : f N = ∑ i ∈ ({N, 3, 2, 1, 0} : Finset ℕ), (X ^ i : (ZMod 2)[X]) := by
      unfold f
      simp [hN0, hN1, hN2, hN3]
      ring
    have hg_eq : g N = ∑ i ∈ ({N, 4, 3, 2, 1, 0} : Finset ℕ), (X ^ i : (ZMod 2)[X]) := by
      unfold g
      simp [hN0, hN1, hN2, hN3, hN4]
      ring
    have hfp_eq : f N * (X + 1) = ∑ i ∈ ({N + 1, N, 4, 0} : Finset ℕ), (X ^ i : (ZMod 2)[X]) := by
      rw [hfp]
      simp [hN0, hN4, hN10, hN14, hN1N]
      ring
    have hgp_eq : g N * (X + 1) = ∑ i ∈ ({N + 1, N, 5, 0} : Finset ℕ), (X ^ i : (ZMod 2)[X]) := by
      rw [hgp]
      simp [hN0, hN5, hN10, hN15, hN1N]
      ring
    rw [hfp_eq, hgp_eq, hf_eq, hg_eq,
      hsum_eq _ ⟨N + 1, by simp⟩, hsum_eq _ ⟨N + 1, by simp⟩,
      hsum_eq _ ⟨N, by simp⟩, hsum_eq _ ⟨N, by simp⟩]
    have hc1 : ({N + 1, N, 4, 0} : Finset ℕ).card = 4 := by
      simp [hN0, hN4, hN10, hN14, hN1N]
    have hc2 : ({N + 1, N, 5, 0} : Finset ℕ).card = 4 := by
      simp [hN0, hN5, hN10, hN15, hN1N]
    have hc3 : ({N, 3, 2, 1, 0} : Finset ℕ).card = 5 := by
      simp [hN0, hN1, hN2, hN3]
    have hc4 : ({N, 4, 3, 2, 1, 0} : Finset ℕ).card = 6 := by
      simp [hN0, hN1, hN2, hN3, hN4]
    rw [hc1, hc2, hc3, hc4]
    omega

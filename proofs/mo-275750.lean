import OMAStatements.S_mo_275750
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_275750.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K V _ _ _ T s n k hnil
    let A : Module.End K V := T ^ s
    let Q : Module.End K V := ∑ j ∈ Finset.range k, A ^ j
    have hfac : A ^ k - 1 = (A - 1) * Q := by
      have htel : ∀ m : ℕ, (A - 1) * (∑ j ∈ Finset.range m, A ^ j) = A ^ m - 1 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
          abel
      exact (htel k).symm
    have hcomm : Commute (A - 1) Q := by
      change (A - 1) * Q = Q * (A - 1)
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sub_mul, one_mul, mul_sub, mul_one, ← pow_succ', ← pow_succ]
    have hpow : T ^ (k * s) = A ^ k := by rw [mul_comm, pow_mul]
    rw [hpow, hfac, hcomm.mul_pow, hnil, zero_mul]
  · intro K V _ _ _ N n hnil hne
    have hex : ∃ v : V, (N ^ n) v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      ext v
      exact hall v
    obtain ⟨v, hv⟩ := hex
    have hli : LinearIndependent K (fun j : Fin (n + 1) ↦ (N ^ j.val) v) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      classical
      by_contra hnot
      push Not at hnot
      have hS : (Finset.univ.filter fun j : Fin (n + 1) ↦ c j ≠ 0).Nonempty := by
        obtain ⟨j, hj⟩ := hnot
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let j0 : Fin (n + 1) := (Finset.univ.filter fun j : Fin (n + 1) ↦ c j ≠ 0).min' hS
      have hj0_ne : c j0 ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2
      have hmin : ∀ j : Fin (n + 1), j < j0 → c j = 0 := fun j hlt ↦ by
        by_contra hcj
        have hle := Finset.min'_le (Finset.univ.filter fun j : Fin (n + 1) ↦ c j ≠ 0) j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩)
        exact (not_lt.mpr hle) hlt
      have happ := congrArg (fun w : V ↦ (N ^ (n - j0.val)) w) hc
      simp only [map_sum, map_smul, map_zero] at happ
      have hsum : ∑ j : Fin (n + 1), c j • (N ^ (n - j0.val)) ((N ^ j.val) v) =
          c j0 • (N ^ n) v := by
        rw [Finset.sum_eq_single j0]
        · have he : (n - j0.val) + j0.val = n := by have := j0.2; omega
          rw [show (N ^ (n - j0.val)) ((N ^ j0.val) v) = (N ^ ((n - j0.val) + j0.val)) v by
            rw [pow_add]; rfl, he]
        · intro j _ hne_j
          rcases lt_or_gt_of_ne hne_j with hlt | hgt
          · rw [hmin j hlt, zero_smul]
          · have he : n + 1 ≤ (n - j0.val) + j.val := by
              have : j0.val < j.val := hgt
              have := j0.2
              omega
            have hz : N ^ ((n - j0.val) + j.val) = 0 := by
              rw [show (n - j0.val) + j.val = (n + 1) + ((n - j0.val) + j.val - (n + 1)) by omega,
                pow_add, hnil, zero_mul]
            rw [show (N ^ (n - j0.val)) ((N ^ j.val) v) = (N ^ ((n - j0.val) + j.val)) v by
              rw [pow_add]; rfl, hz, LinearMap.zero_apply, smul_zero]
        · intro h; exact (h (Finset.mem_univ j0)).elim
      rw [hsum] at happ
      exact hv ((smul_eq_zero.mp happ).resolve_left hj0_ne)
    refine ⟨v, hli, fun hfin ↦ ?_⟩
    have : FiniteDimensional K V := hfin
    simpa [Fintype.card_fin] using hli.fintype_card_le_finrank
  · intro K V _ _ _ T s n hs hn
    rw [hs, sub_self, zero_pow (by omega)]

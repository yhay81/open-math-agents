import OMAStatements.S_mo_292600
import Mathlib

open OMA.S_mo_292600 Module

theorem OMA.solution : type_of% @OMA.S_mo_292600.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ m V _ _ _ f h0 hinj hsurj hex
    cases m with
    | zero =>
      rw [Fin.sum_univ_one]
      simp [h0 rfl]
    | succ m' =>
      have hm : 0 < m' + 1 := Nat.succ_pos m'
      have hpart : ∀ (k : ℕ) (hk : k < m' + 1),
          (∑ i ∈ Finset.univ.filter (fun i : Fin (m' + 2) => i.val ≤ k),
            (-1 : ℤ) ^ i.val * (finrank K (V i) : ℤ)) =
          (-1 : ℤ) ^ k * (finrank K (LinearMap.range (f ⟨k, hk⟩)) : ℤ) := by
        intro k
        induction k with
        | zero =>
          intro hk
          have hfilt : Finset.univ.filter (fun i : Fin (m' + 2) => i.val ≤ 0) = {0} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff, Fin.val_zero]; omega
          rw [hfilt, Finset.sum_singleton, Fin.val_zero, pow_zero, one_mul, one_mul]
          have hr : finrank K (LinearMap.range (f ⟨0, hk⟩)) = finrank K (V 0) :=
            LinearMap.finrank_range_of_inj (hinj hm)
          exact congr_arg Nat.cast hr.symm
        | succ k ih =>
          intro hk
          have hk' : k < m' + 1 := Nat.lt_of_succ_lt hk
          have hih := ih hk'
          have hfilt : Finset.univ.filter (fun i : Fin (m' + 2) => i.val ≤ k + 1) =
              insert ⟨k + 1, by omega⟩
                (Finset.univ.filter (fun i : Fin (m' + 2) => i.val ≤ k)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]; omega
          have hnotin : (⟨k + 1, by omega⟩ : Fin (m' + 2)) ∉
              Finset.univ.filter (fun i : Fin (m' + 2) => i.val ≤ k) := by simp
          rw [hfilt, Finset.sum_insert hnotin, hih]
          have hrn : finrank K (LinearMap.range (f ⟨k + 1, hk⟩)) +
              finrank K (LinearMap.ker (f ⟨k + 1, hk⟩)) = finrank K (V ⟨k + 1, by omega⟩) :=
            LinearMap.finrank_range_add_finrank_ker (f ⟨k + 1, hk⟩)
          have hker : LinearMap.ker (f ⟨k + 1, hk⟩) = LinearMap.range (f ⟨k, hk'⟩) :=
            (hex k hk).symm
          rw [hker] at hrn
          have hcast : (finrank K (V ⟨k + 1, by omega⟩) : ℤ) =
              (finrank K (LinearMap.range (f ⟨k + 1, hk⟩)) : ℤ) +
              (finrank K (LinearMap.range (f ⟨k, hk'⟩)) : ℤ) := by exact_mod_cast hrn.symm
          change (-1 : ℤ) ^ (k + 1) * (finrank K (V ⟨k + 1, by omega⟩) : ℤ) +
              (-1 : ℤ) ^ k * (finrank K (LinearMap.range (f ⟨k, hk'⟩)) : ℤ) = _
          rw [hcast, pow_succ]
          ring
      have hlast := hpart m' (Nat.lt_succ_self m')
      have hall : Finset.univ =
          insert (⟨m' + 1, by omega⟩ : Fin (m' + 2))
            (Finset.univ.filter (fun i : Fin (m' + 2) => i.val ≤ m')) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
          Fin.ext_iff, true_iff]; omega
      have hnotin : (⟨m' + 1, by omega⟩ : Fin (m' + 2)) ∉
          Finset.univ.filter (fun i : Fin (m' + 2) => i.val ≤ m') := by simp
      rw [hall, Finset.sum_insert hnotin, hlast]
      have htop : LinearMap.range (f ⟨m', Nat.lt_succ_self m'⟩) = ⊤ :=
        LinearMap.range_eq_top.mpr (hsurj hm)
      have hdim_last : finrank K (LinearMap.range (f ⟨m', Nat.lt_succ_self m'⟩)) =
          finrank K (V ⟨m' + 1, by omega⟩) := by
        rw [htop]; exact finrank_top K (V ⟨m' + 1, by omega⟩)
      have hcast : (finrank K (LinearMap.range (f ⟨m', Nat.lt_succ_self m'⟩)) : ℤ) =
          (finrank K (V ⟨m' + 1, by omega⟩) : ℤ) := by exact_mod_cast hdim_last
      change (-1 : ℤ) ^ (m' + 1) * (finrank K (V ⟨m' + 1, by omega⟩) : ℤ) +
          (-1 : ℤ) ^ m' * (finrank K (LinearMap.range (f ⟨m', Nat.lt_succ_self m'⟩)) : ℤ) = 0
      rw [hcast, pow_succ]
      ring
  · intro K _ n a b c h
    have hsum : (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) * (b i : ℤ)) =
        (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) * (a i : ℤ)) +
        (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) * (c i : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (b i : ℤ) = (a i : ℤ) + (c i : ℤ) := by exact_mod_cast h i
      rw [hi]; ring
    omega
  · intro r hr
    constructor
    · rw [Fin.sum_univ_two]; norm_num; ring
    · simp only [Module.finrank_pi, Fintype.card_fin]
      omega

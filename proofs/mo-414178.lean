import OMAStatements.S_mo_414178
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_414178.main := by
  constructor
  · intro K _ U V W _ _ _ _ _ _ _ f g hgf
    have hle : LinearMap.range f ≤ LinearMap.ker g := by
      rintro v ⟨u, rfl⟩
      exact LinearMap.mem_ker.mpr (by
        have := LinearMap.congr_fun hgf u
        simpa [LinearMap.comp_apply] using this)
    have hfr : Module.finrank K (LinearMap.range f) ≤ Module.finrank K (LinearMap.ker g) :=
      Submodule.finrank_mono hle
    have hrn : Module.finrank K (LinearMap.range g) + Module.finrank K (LinearMap.ker g) =
        Module.finrank K V :=
      LinearMap.finrank_range_add_finrank_ker g
    exact ⟨hle, hfr, by omega⟩
  · intro c r b hr0 hle hb
    have hcb : ∀ k : ℕ, (c k : ℤ) - (b k : ℤ) = (r k : ℤ) + (r (k + 1) : ℤ) := by
      intro k
      have hk := hle k
      have hbk := hb k
      omega
    have hsum : ∀ m : ℕ,
        (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * ((c k : ℤ) - (b k : ℤ))) =
        (r (m + 1) : ℤ) := by
      intro m
      induction m with
      | zero =>
          simp [hcb 0, hr0]
      | succ m ih =>
          rw [Finset.sum_range_succ]
          have hshift :
              (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m + 1 - k) * ((c k : ℤ) - (b k : ℤ))) =
              -(∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * ((c k : ℤ) - (b k : ℤ))) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hexp : m + 1 - k = (m - k) + 1 := by omega
            rw [hexp, pow_succ]
            ring
          rw [hshift, ih]
          simp [hcb (m + 1)]
    refine ⟨fun k => by have := hb k; omega, ?_, ?_⟩
    · intro m
      refine ⟨hsum m, ?_⟩
      have hdiff :
          (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (c k : ℤ)) -
          (∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) * (b k : ℤ)) =
          (r (m + 1) : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        have : ∀ k, (-1 : ℤ) ^ (m - k) * (c k : ℤ) - (-1 : ℤ) ^ (m - k) * (b k : ℤ) =
            (-1 : ℤ) ^ (m - k) * ((c k : ℤ) - (b k : ℤ)) := fun k => by ring
        simp_rw [this]
        exact hsum m
      omega
    · intro n hrn
      have hs := hsum n
      rw [hrn, Nat.cast_zero] at hs
      have hmul : (-1 : ℤ) ^ n *
          (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) * ((c k : ℤ) - (b k : ℤ))) = 0 := by
        rw [hs, mul_zero]
      rw [Finset.mul_sum] at hmul
      have hsign : ∀ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ n * ((-1 : ℤ) ^ (n - k) * ((c k : ℤ) - (b k : ℤ))) =
          (-1 : ℤ) ^ k * (c k : ℤ) - (-1 : ℤ) ^ k * (b k : ℤ) := by
        intro k hk
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hpow : (-1 : ℤ) ^ n * (-1 : ℤ) ^ (n - k) = (-1 : ℤ) ^ k := by
          rw [← pow_add]
          have : n + (n - k) = k + 2 * (n - k) := by omega
          rw [this, pow_add, pow_mul]
          norm_num
        rw [← mul_assoc, hpow]
        ring
      rw [Finset.sum_congr rfl hsign, Finset.sum_sub_distrib] at hmul
      omega

import OMAStatements.S_mo_482910
import Mathlib

open OMA.S_mo_482910

theorem OMA.solution : type_of% @OMA.S_mo_482910.main := by
  intro K V G _ _ _ _ ρ ι _ π A hidem hsum hcomm hmap
  constructor
  · intro htate i w hw
    obtain ⟨v, rfl⟩ := hw
    constructor
    · intro hinv
      have hmemA : π i v ∈ A := (htate (π i v)).mp hinv
      refine ⟨π i v, hmemA, ?_⟩
      exact LinearMap.congr_fun (hidem i) v
    · rintro ⟨a, ha, heq⟩ g
      rw [← heq]; exact (htate (π i a)).mpr (hmap i ⟨a, ha, rfl⟩) g
  · intro hcomp v
    constructor
    · intro hinv
      have hsum_v : v = ∑ i : ι, π i v := by
        have := LinearMap.congr_fun hsum v
        simpa [LinearMap.sum_apply] using this.symm
      rw [hsum_v]
      refine A.sum_mem fun i _ => ?_
      have hi_inv : ∀ g, ρ g (π i v) = π i v := fun g => by
        have := LinearMap.congr_fun (hcomm i g) v
        change π i (ρ g v) = ρ g (π i v) at this
        rw [← this, hinv g]
      have hmem := (hcomp i (π i v) ⟨v, rfl⟩).mp hi_inv
      exact hmap i hmem
    · intro hv g
      have hsum_v : v = ∑ i : ι, π i v := by
        have := LinearMap.congr_fun hsum v
        simpa [LinearMap.sum_apply] using this.symm
      rw [hsum_v, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (hcomp i (π i v) ⟨v, rfl⟩).mpr ⟨v, hv, rfl⟩ g

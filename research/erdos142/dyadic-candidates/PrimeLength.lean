import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3
import Mathlib

/-! Exact fixed-scale values for long progressions via a prime hitting modulus. -/

namespace Erdos142PrimeLength

open Erdos142 Finset OMA.R_Erdos142_erdos_142_variants_lower_R3

theorem block_upper (k N : ℕ) (hk : 1 < k) : r k N ≤ N - N / k := by
  have small (m : ℕ) : r k m ≤ m := by
    obtain ⟨S,hS,_,h⟩ := exists_maximizer hk m
    simpa [h, Nat.card_Icc] using card_le_card hS
  have strict : r k k < k := by
    obtain ⟨S,hS,hf,h⟩ := exists_maximizer hk k
    by_contra! hge
    have heq : S = Icc 1 k := eq_of_subset_of_card_le hS (by simpa [h] using hge)
    apply (apFree_iff hk).mp hf
    refine ⟨1,1,by decide,?_⟩
    intro i hi
    change 1 + i * 1 ∈ S
    simp [heq, show 1 + i ≤ k by omega]
  have hmul := r_mul_le hk k (N / k)
  have hadd := r_add_le hk (N / k * k) (N % k)
  have hsum : N / k * k + N % k = N := Nat.div_add_mod' N k
  rw [hsum] at hadd
  have he : N / k * (r k k + 1) ≤ N / k * k :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add, Nat.mul_one] at he
  have hrem := small (N % k)
  omega

theorem prime_hitting_lower (p k N : ℕ) (hp : p.Prime) (hpk : p ≤ k)
    (hlen : N ≤ (k-1) * p) : N - N / p ≤ r k N := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hk : 1 < k := hp.one_lt.trans_le hpk
  let I := Icc 1 N
  let holes := (Icc 1 (N / p)).image (fun t => p*t)
  let S := I \ holes
  have hsub : S ⊆ Icc 1 N := sdiff_subset
  have hfree : (S : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff hk).mpr
    rintro ⟨a,d,hd,hall⟩
    have first : a ∈ Icc 1 N := hsub (by simpa using hall 0 (by omega))
    have last := mem_Icc.mp (hsub (hall (k-1) (by omega)))
    have hdlt : d < p := by
      by_contra! hdp
      have hm := Nat.mul_le_mul_left (k-1) hdp
      have ha := (mem_Icc.mp first).1
      omega
    have hdz : (d : ZMod p) ≠ 0 := by
      intro hz
      exact (not_le_of_gt hdlt) (Nat.le_of_dvd hd ((ZMod.natCast_eq_zero_iff d p).mp hz))
    let i := (-(a : ZMod p) / (d : ZMod p)).val
    have hip : i < p := ZMod.val_lt _
    have hit := hall i (hip.trans_le hpk)
    change a + i*d ∈ I \ holes at hit
    obtain ⟨hI,hnot⟩ := mem_sdiff.mp hit
    apply hnot
    have hz : ((a + i*d : ℕ) : ZMod p) = 0 := by
      simp only [Nat.cast_add,Nat.cast_mul,i,ZMod.natCast_zmod_val]
      field_simp
      ring
    obtain ⟨t,ht⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hz
    apply mem_image.mpr
    refine ⟨t,mem_Icc.mpr ⟨?_,?_⟩,ht.symm⟩
    · have ha : 1 ≤ a + i*d := (mem_Icc.mp hI).1
      rw [ht] at ha
      by_contra! hzero
      have ht0 : t=0 := by omega
      simp [ht0] at ha
    · apply (Nat.le_div_iff_mul_le hp.pos).mpr
      simpa [Nat.mul_comm, ← ht] using (mem_Icc.mp hI).2
  have hcard := card_le_card_sdiff_add_card (s := I) (t := holes)
  change I.card ≤ S.card + holes.card at hcard
  have hi : I.card = N := by simp [I]
  have hc : holes.card ≤ N / p := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel_right] using
      (card_image_le (s := Icc 1 (N/p)) (f := fun t => p*t))
  have bound := card_le_r hsub hfree
  omega

theorem prime_length_exact (p N : ℕ) (hp : p.Prime) (hN : N ≤ (p-1)*p) :
    r p N = N - N / p :=
  le_antisymm (block_upper p N hp.one_lt) (prime_hitting_lower p p N hp le_rfl hN)

end Erdos142PrimeLength
#print axioms Erdos142PrimeLength.prime_length_exact

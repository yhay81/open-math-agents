import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3
import Mathlib

/-! A divisor obstruction for equality in the disjoint-block bound for long arithmetic progressions. -/

namespace Erdos142Mersenne

open Erdos142 Finset OMA.R_Erdos142_erdos_142_variants_lower_R3

structure Holes (k q : ℕ) where
  x : ℕ → ℕ
  location : ∀ i < q, i*k < x i ∧ x i ≤ (i+1)*k
  hits : ∀ a d, 0 < a → 0 < d → a+(k-1)*d ≤ q*k →
    ∃ i < q, ∃ j < k, x i = a + j*d

theorem holes_of_extremal {k q : ℕ} (hk : 1 < k)
    (hr : r k (q*k) = q*k-q) : Nonempty (Holes k q) := by
  classical
  obtain ⟨S,hS,hfree,hcard⟩ := exists_maximizer hk (q*k)
  let T := Icc 1 (q*k) \ S
  have hqk : q ≤ q*k := by simpa using Nat.mul_le_mul_left q (show 1 ≤ k by omega)
  have hT : T.card = q := by
    dsimp [T]
    rw [card_sdiff_of_subset hS]
    simp only [Nat.card_Icc, Nat.add_sub_cancel_right]
    omega
  have hit (a d : ℕ) (ha : 0 < a) (hd : 0 < d) (hl : a+(k-1)*d ≤ q*k) :
      ∃ j < k, a+j*d∈T := by
    by_contra! h
    apply (apFree_iff hk).mp hfree
    refine ⟨a,d,hd,?_⟩
    intro j hj
    change a+j*d ∈ S
    have ht := h j hj
    have hm := Nat.mul_le_mul_right d (show j ≤ k-1 by omega)
    have hi : a+j*d ∈ Icc 1 (q*k) := mem_Icc.mpr ⟨by omega, by omega⟩
    by_contra hn
    exact ht (mem_sdiff.mpr ⟨hi,hn⟩)
  have one (i : ℕ) (hi : i < q) : ∃ t∈T, i*k < t ∧ t ≤ (i+1)*k := by
    have he := Nat.mul_le_mul_right k (show i+1 ≤ q by omega)
    rw [Nat.add_mul,Nat.one_mul] at he
    obtain ⟨j,hj,hmem⟩ := hit (i*k+1) 1 (by omega) (by decide) (by simpa using (show i*k+1+(k-1) ≤ q*k by omega))
    exact ⟨_,hmem,by omega,by simp only [Nat.add_mul,Nat.one_mul,Nat.mul_one]; omega⟩
  let x (i : ℕ) := if hi : i < q then (one i hi).choose else 0
  have spec (i : ℕ) (hi : i < q) : x i∈T ∧ i*k < x i ∧ x i ≤ (i+1)*k := by
    simpa [x,hi] using (one i hi).choose_spec
  have lt (i j : ℕ) (hij : i < j) (hj : j < q) : x i < x j := by
    exact lt_of_le_of_lt ((spec i (by omega)).2.2.trans (Nat.mul_le_mul_right k hij))
      (spec j hj).2.1
  have inj : Set.InjOn x (range q) := by
    intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    rcases lt_trichotomy i j with h | h | h
    · exact ((lt i j h hj').ne he).elim
    · exact h
    · exact ((lt j i h hi').ne he.symm).elim
  have eqT : (range q).image x = T := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact (spec i (mem_range.mp hi)).1
    · rw [card_image_of_injOn inj,card_range,hT]
  refine ⟨⟨x,fun i hi => (spec i hi).2,?_⟩⟩
  intro a d ha hd hl
  obtain ⟨j,hj,hmem⟩ := hit a d ha hd hl
  rw [← eqT] at hmem
  obtain ⟨i,hi,he⟩ := mem_image.mp hmem
  exact ⟨i,mem_range.mp hi,j,hj,he⟩

namespace Holes

theorem increasing {k q : ℕ} (H : Holes k q) {i j : ℕ} (hij : i < j) (hj : j < q) :
    H.x i < H.x j :=
  lt_of_le_of_lt ((H.location i (by omega)).2.trans (Nat.mul_le_mul_right k hij))
    (H.location j hj).1

theorem gap_le {k q : ℕ} (H : Holes k q) (hk : 1 < k) (i : ℕ) (hi : i+1 < q) :
    H.x (i+1) ≤ H.x i+k := by
  by_contra! h
  have hbig := (H.location (i+1) hi).2.trans (Nat.mul_le_mul_right k (show i+1+1 ≤ q by omega))
  obtain ⟨n,hn,j,hj,he⟩ := H.hits (H.x i+1) 1 (by omega) (by decide)
    (by simp only [Nat.mul_one]; omega)
  simp only [Nat.mul_one] at he
  rcases lt_or_ge i n with hni | hni
  · rcases eq_or_lt_of_le (show i+1 ≤ n by omega) with h' | h'
    · rw [← h'] at he
      omega
    · have hlt := H.increasing h' hn
      omega
  · rcases eq_or_lt_of_le hni with h' | h'
    · rw [h'] at he
      omega
    · have hlt := H.increasing h' (by omega)
      omega

def residues {k q : ℕ} (H : Holes k q) (s d : ℕ) (hd : 0 < d) (i : Fin d) : Fin d :=
  ⟨H.x (s+i.val) % d, Nat.mod_lt _ hd⟩

theorem residue_bijective {k q : ℕ} (H : Holes k q) (hk : 1 < k)
    (s d : ℕ) (hd : 0 < d) (hsd : s+d ≤ q) : Function.Bijective (H.residues s d hd) := by
  let b := s*k+1
  let rel (i : Fin d) : Fin d := ⟨(H.x (s+i.val)-b)%d,Nat.mod_lt _ hd⟩
  have hs : Function.Surjective rel := by
    intro r
    have hr := r.isLt
    have he := Nat.mul_le_mul_right k hsd
    have hk' : (k-1)*d+d=k*d := by
      rw [← Nat.succ_mul]; congr 1; omega
    have hlen : b+r.val+(k-1)*d ≤ q*k := by
      dsimp [b]; rw [Nat.add_mul, Nat.mul_comm d k] at he; omega
    obtain ⟨n,hn,j,hj,hx⟩ := H.hits (b+r.val) d (by dsimp [b]; omega) hd hlen
    have hloc := H.location n hn
    have upper := Nat.mul_le_mul_right d (show j ≤ k-1 by omega)
    have bounds : s ≤ n ∧ n < s+d := by
      constructor
      · by_contra! hn'
        have hmul := Nat.mul_le_mul_right k (show n+1 ≤ s by omega)
        dsimp [b] at hx; omega
      · by_contra! hn'
        have hmul := Nat.mul_le_mul_right k hn'
        rw [Nat.add_mul, Nat.mul_comm d k] at hmul
        dsimp [b] at hx; omega
    refine ⟨⟨n-s,by omega⟩,Fin.ext ?_⟩
    change (H.x (s+(n-s))-b)%d = r.val
    rw [show s+(n-s)=n by omega,hx, show b+r.val+j*d-b=r.val+j*d by omega]
    simp [Nat.mod_eq_of_lt hr]
  have hi := Finite.injective_iff_surjective.mpr hs
  have absInj : Function.Injective (H.residues s d hd) := by
    intro i j he
    apply hi
    apply Fin.ext
    have hc : H.x (s+i.val) ≡ H.x (s+j.val) [MOD d] := congrArg Fin.val he
    have base (u : Fin d) : b ≤ H.x (s+u.val) := by
      have hloc := (H.location (s+u.val) (by have := u.isLt; omega)).1
      have hmul := Nat.mul_le_mul_right k (show s ≤ s+u.val by omega)
      dsimp [b]; omega
    change H.x (s+i.val)-b ≡ H.x (s+j.val)-b [MOD d]
    apply Nat.ModEq.add_left_cancel' b
    simpa only [Nat.add_sub_of_le (base i), Nat.add_sub_of_le (base j)] using hc
  exact ⟨absInj,Finite.surjective_of_injective absInj⟩

theorem adjacent_avoids_divisor {k q : ℕ} (H : Holes k q) (hk : 1 < k)
    (i d : ℕ) (hi : i+1 < q) (hd : 2 ≤ d) (hdq : d ≤ q) :
    ¬d ∣ H.x (i+1)-H.x i := by
  let s := min i (q-d)
  have hsi : s ≤ i := min_le_left _ _
  have hsq : s+d ≤ q := by have := min_le_right i (q-d); dsimp [s]; omega
  have hwin : i+1 < s+d := by dsimp [s]; omega
  let a : Fin d := ⟨i-s,by omega⟩
  let b : Fin d := ⟨i+1-s,by omega⟩
  have hA : s+a.val=i := by dsimp [a]; omega
  have hB : s+b.val=i+1 := by dsimp [b]; omega
  intro hdiv
  have hcon := (Nat.modEq_iff_dvd' (H.increasing (by omega : i < i+1) hi).le).mpr hdiv
  have hab : H.residues s d (by omega) a = H.residues s d (by omega) b := by
    apply Fin.ext
    change H.x (s+a.val)%d=H.x (s+b.val)%d
    simpa only [Nat.ModEq,hA,hB] using hcon
  have he := (H.residue_bijective hk s d (by omega) hsq).1 hab
  have hev := congrArg Fin.val he
  omega

end Holes

theorem prime_of_extremal (q : ℕ) (hq : 3 ≤ q)
    (hr : r (2*q) (q*(2*q)) = q*(2*q)-q) : (2*q-1).Prime := by
  let k := 2*q
  have hk : 1 < k := by dsimp [k]; omega
  obtain ⟨H⟩ := holes_of_extremal hk hr
  by_contra hnp
  let p := (2*q-1).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp2 : 2 ≤ p := hp.two_le
  have hpq : p ≤ q := by
    have hs : p^2 ≤ 2*q-1 := Nat.minFac_sq_le_self (by omega) hnp
    have hmul := Nat.mul_le_mul_right p hp2
    rw [sq] at hs
    omega
  have gap (i : ℕ) (hi : i+1 < q) : H.x (i+1) ≤ H.x i+(k-3) := by
    have bound := H.gap_le hk i hi
    have evenGap := H.adjacent_avoids_divisor hk i 2 hi (by decide) (by omega)
    have primeGap := H.adjacent_avoids_divisor hk i p hi hp2 hpq
    have hpd : p ∣ 2*q-1 := Nat.minFac_dvd _
    dsimp [k] at bound ⊢
    have hne : H.x (i+1)-H.x i ≠ 2*q-1 := by
      intro he
      apply primeGap
      rw [he]
      exact hpd
    omega
  have all (i : ℕ) (hi : i < q) : H.x i ≤ H.x 0+i*(k-3) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := ih (by omega)
      have g := gap i hi
      rw [Nat.succ_mul]
      omega
  have last := (H.location (q-1) (by omega)).1
  have first := (H.location 0 (by omega)).2
  have terminal := all (q-1) (by omega)
  simp only [Nat.zero_add, Nat.one_mul] at first
  have hsplit : (q-1)*k = (q-1)*(k-3)+3*(q-1) := by
    have he : k = (k-3)+3 := by dsimp [k]; omega
    conv_lhs => rw [he,Nat.mul_add]
    rw [Nat.mul_comm (q-1) 3]
  rw [hsplit] at last
  dsimp [k] at first
  omega

end Erdos142Mersenne

/- The two forward estimates are reproduced from the event contribution PrimeLength.lean. -/
namespace Erdos142Mersenne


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


theorem mersenne_length_iff (q : ℕ) (hq : 3 ≤ q) :
    r (2*q) (q*(2*q)) = q*(2*q)-q ↔ (2*q-1).Prime := by
  refine ⟨prime_of_extremal q hq,?_⟩
  intro hp
  let p := 2*q-1
  have hkp : 2*q=p+1 := by dsimp [p]; omega
  have hqle : q+1 ≤ p := by dsimp [p]; omega
  have hlen : q*(2*q) ≤ (2*q-1)*p := by
    change q*(2*q) ≤ p*p
    rw [hkp]
    nlinarith [Nat.mul_le_mul_right p hqle]
  have hdiv : q*(2*q)/p=q := by
    rw [hkp, Nat.mul_add, Nat.mul_one]
    have hpos : 0 < p := by omega
    rw [Nat.mul_comm q p,Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega : q < p), Nat.add_zero]
  have lo := prime_hitting_lower p (2*q) (q*(2*q)) hp (by omega) hlen
  rw [hdiv] at lo
  have up := block_upper (2*q) (q*(2*q)) (by omega)
  rw [Nat.mul_div_cancel q (by omega : 0 < 2*q)] at up
  exact le_antisymm up lo

theorem dyadic_mersenne_criterion (s : ℕ) (hs : 2 ≤ s) :
    r (2^(s+1)) (2^(2*s+1)) = 2^(2*s+1)-2^s ↔ (2^(s+1)-1).Prime := by
  have hh : 2^2 ≤ 2^s := Nat.pow_le_pow_right (by decide) hs
  have hq : 3 ≤ 2^s := by omega
  have hk : 2^(s+1) = 2*2^s := by rw [pow_succ,Nat.mul_comm]
  have hn : 2^(2*s+1) = 2^s*(2*2^s) := by
    rw [show 2*s+1=s+(s+1) by omega, pow_add, hk]
  rw [hk,hn]
  exact mersenne_length_iff (2^s) hq

theorem one_extra_hole (q : ℕ) (hq : 7 ≤ q)
    (hc : ¬(2*q-1).Prime) (hp : (2*q-3).Prime) :
    r (2*q) (q*(2*q)) = q*(2*q)-(q+1) := by
  let p := 2*q-3
  have hkp : 2*q=p+3 := by dsimp [p]; omega
  have hqle : q+1 ≤ p := by dsimp [p]; omega
  have hlen : q*(2*q) ≤ (2*q-1)*p := by
    have hk' : 2*q-1 = p+2 := by dsimp [p]; omega
    rw [hkp, show p+3-1=p+2 by omega]
    have hh := Nat.mul_le_mul_right p hqle
    nlinarith
  have hdiv : q*(2*q)/p=q+1 := by
    have hnum : q*(2*q) = p*(q+1)+(q+3) := by
      rw [hkp]; nlinarith
    have hpos : 0 < p := by omega
    have hr : q+3 < p := by dsimp [p]; omega
    rw [hnum,Nat.mul_add_div hpos,Nat.div_eq_of_lt hr,Nat.add_zero]
  have lo := prime_hitting_lower p (2*q) (q*(2*q)) hp (by omega) hlen
  rw [hdiv] at lo
  have up := block_upper (2*q) (q*(2*q)) (by omega)
  rw [Nat.mul_div_cancel q (by omega : 0 < 2*q)] at up
  have ne := mt (mersenne_length_iff q (by omega)).mp hc
  omega

end Erdos142Mersenne
#print axioms Erdos142Mersenne.mersenne_length_iff
#print axioms Erdos142Mersenne.dyadic_mersenne_criterion

#print axioms Erdos142Mersenne.one_extra_hole

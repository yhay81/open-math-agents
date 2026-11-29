import PrimeGapInduction
import PrimeGapGrid
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3

/-! Exact extremal numbers for ordinary intervals in a prime-gap regime. -/
namespace Erdos142PrimeGap
open Finset Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R3

theorem interval_upper {k p g G H N : ℕ} (hk : 1 < k) (hG : 3 ≤ G)
    (he : k=p+g) (hp : 2*G*g ≤ p)
    (rough : ∀ z, p < z → z ≤ k → ∃ d, 2 ≤ d ∧ d ≤ G ∧ d ∣ z)
    (hH : G < H) (hN : H*p+2*g ≤ N) :
    r k N ≤ N-H := by
  classical
  obtain ⟨S,sub,free,card⟩ := exists_maximizer hk N
  let P (a : ℕ) := a ∉ S
  have inf : (Set.ofPred P).Infinite := S.finite_toSet.infinite_compl
  let X : HittingSequence k := {
    x := Nat.nth P
    strict := Nat.nth_strictMono inf
    hit := by
      intro a d hd
      have ex : ∃ j < k, P (a+j*d) := by
        by_contra! h
        apply (apFree_iff hk).mp free
        refine ⟨a,d,hd,?_⟩
        intro j hj
        simpa [P] using h j hj
      obtain ⟨j,hj,miss⟩ := ex
      exact ⟨Nat.count P (a+j*d),j,hj,Nat.nth_count (p := P) miss⟩ }
  have zero : X.x 0=0 := by
    apply Nat.nth_zero_of_zero
    intro h
    have := (mem_Icc.mp (sub h)).1
    omega
  have distance := X.threshold_span p g G hG he hp (by omega) rough H hH 0
  rw [Nat.zero_add,zero,Nat.zero_add] at distance
  have small : X.x H ≤ N := by omega
  have subset : S ⊆ range (N+1) := by
    intro i hi
    exact mem_range.mpr (by have := (mem_Icc.mp (sub hi)).2; omega)
  have count : Nat.count P (N+1) = N+1-S.card := by
    rw [Nat.count_eq_card_filter_range]
    have eq : (range (N+1)).filter P = range (N+1) \ S := by
      ext x; simp [P]
    rw [eq,card_sdiff_of_subset subset,card_range]
  have outside : P (N+1) := by
    intro mem
    have := (mem_Icc.mp (sub mem)).2
    omega
  have endpoint : X.x (Nat.count P (N+1))=N+1 := Nat.nth_count outside
  have hi : H < Nat.count P (N+1) := X.strict.lt_iff_lt.mp (by omega)
  omega

theorem interval_lower {k p g t N : ℕ} (hp : p.Prime) (hg : 2 ≤ g)
    (he : k=p+g) (ht : 2 ≤ t) (hN : N ≤ p*(k-1))
    (hr : N < (t+1)*p+2*g) :
    N-t ≤ r k N := by
  classical
  have hk : 1 < k := by have := hp.one_lt; omega
  have kval : k-1=p+(g-1) := by omega
  have hbig : 2*g-1 ≤ (t+1)*(g-1) := by
    have := Nat.mul_le_mul_right (g-1) (show 3 ≤ t+1 by omega)
    omega
  let H := (range t).image (fun i => k+i*p)
  let S := Icc 1 N \ H
  have sub : S ⊆ Icc 1 N := sdiff_subset
  have free : (S : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff hk).mpr
    rintro ⟨a,d,hd,all⟩
    have ha : 0 < a := (mem_Icc.mp (sub (by simpa using all 0 (by omega)))).1
    have hlen := (mem_Icc.mp (sub (all (k-1) (by omega)))).2
    have hdp : d < p := by
      by_contra! h
      have hm := Nat.mul_le_mul_left (k-1) h
      rw [Nat.mul_comm p] at hN
      omega
    have hdt : d ≤ t := by
      by_contra! h
      have hm := Nat.mul_le_mul_left (k-1) (show t+1 ≤ d by omega)
      have hl : (k-1)*(t+1)=(t+1)*p+(t+1)*(g-1) := by rw [kval]; ring
      omega
    have endpt : N < k+(t-1)*p+k := by
      have hl : (t-1)*p+2*p=(t+1)*p := by rw [← Nat.add_mul]; congr 1; omega
      omega
    obtain ⟨i,hi,j,hj,eq⟩ := finite_grid_hits hk ht hp.pos (by omega : p ≤ k)
      hd hdt (Nat.coprime_of_lt_prime (by omega) hdp hp).symm ha hlen endpt
    exact (mem_sdiff.mp (all j hj : a+j*d∈S)).2 (mem_image.mpr ⟨i,mem_range.mpr hi,eq⟩)
  have hcard := card_le_card_sdiff_add_card (s := Icc 1 N) (t := H)
  change (Icc 1 N).card ≤ S.card+H.card at hcard
  have ncard : (Icc 1 N).card=N := by simp
  have ch : H.card ≤ t := by simpa [H] using
    (card_image_le (s := range t) (f := fun i => k+i*p))
  have := card_le_r sub free
  omega

/-- Exact ordinary interval extremal function in the prime-gap regime. -/
theorem exact_interval {k p g G N : ℕ} (hp : p.Prime) (hg : 2 ≤ g)
    (hG : 3 ≤ G) (he : k=p+g) (hgap : 2*G*g ≤ p)
    (rough : ∀ z, p < z → z ≤ k → ∃ d, 2 ≤ d ∧ d ≤ G ∧ d ∣ z)
    (hN : N ≤ p*(k-1)) (ht : G < (N-2*g)/p) :
    r k N=N-(N-2*g)/p := by
  let t := (N-2*g)/p
  have htG : G < t := ht
  have hlow := Nat.div_mul_le_self (N-2*g) p
  have hmod := Nat.mod_lt (N-2*g) hp.pos
  have hrec := Nat.mod_add_div (N-2*g) p
  change (N-2*g)%p+p*t=N-2*g at hrec
  rw [Nat.mul_comm p t] at hrec
  change t*p ≤ N-2*g at hlow
  have hpos : 0 < t*p := Nat.mul_pos (by omega) hp.pos
  have hk : 1 < k := by have := hp.one_lt; omega
  change r k N=N-t
  apply le_antisymm
  · exact interval_upper hk hG he hgap rough htG (by omega)
  · exact interval_lower hp hg he (by omega : 2 ≤ t) hN (by rw [Nat.add_mul,Nat.one_mul]; omega)

end Erdos142PrimeGap
#print axioms Erdos142PrimeGap.exact_interval

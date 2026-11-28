import MersenneCriterion

/-! An exact criterion for saturation on a rectangle with a short remainder. -/

namespace Erdos142Mersenne

open Erdos142 Finset OMA.R_Erdos142_erdos_142_variants_lower_R3

theorem holes_of_extremal_remainder {k q u : ℕ} (hk : 1 < k) (hq : 1 ≤ q)
    (hr : r k (q*k+u) = q*k+u-q) :
    ∃ H : Holes k q, q*k+u < H.x (q-1)+k ∧
      ∀ a d, 0 < a → 0 < d → a+(k-1)*d ≤ q*k+u →
        ∃ i < q, ∃ j < k, H.x i=a+j*d := by
  classical
  obtain ⟨S,hS,hfree,hcard⟩ := exists_maximizer hk (q*k+u)
  let T := Icc 1 (q*k+u) \ S
  have hqk : q ≤ q*k := by simpa using Nat.mul_le_mul_left q (show 1 ≤ k by omega)
  have hT : T.card = q := by
    dsimp [T]
    rw [card_sdiff_of_subset hS]
    simp only [Nat.card_Icc, Nat.add_sub_cancel_right]
    omega
  have hit (a d : ℕ) (ha : 0 < a) (hd : 0 < d) (hl : a+(k-1)*d ≤ q*k+u) :
      ∃ j < k, a+j*d∈T := by
    by_contra! h
    apply (apFree_iff hk).mp hfree
    refine ⟨a,d,hd,?_⟩
    intro j hj
    change a+j*d ∈ S
    have ht := h j hj
    have hm := Nat.mul_le_mul_right d (show j ≤ k-1 by omega)
    have hi : a+j*d ∈ Icc 1 (q*k+u) := mem_Icc.mpr ⟨by omega, by omega⟩
    by_contra hn
    exact ht (mem_sdiff.mpr ⟨hi,hn⟩)
  have one (i : ℕ) (hi : i < q) : ∃ t∈T, i*k < t ∧ t ≤ (i+1)*k := by
    have he := Nat.mul_le_mul_right k (show i+1 ≤ q by omega)
    rw [Nat.add_mul,Nat.one_mul] at he
    obtain ⟨j,hj,hmem⟩ := hit (i*k+1) 1 (by omega) (by decide) (by simpa using (show i*k+1+(k-1) ≤ q*k+u by omega))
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
  have hitsN (a d : ℕ) (ha : 0 < a) (hd : 0 < d) (hl : a+(k-1)*d ≤ q*k+u) :
      ∃ i < q, ∃ j < k, x i = a+j*d := by
    obtain ⟨j,hj,hmem⟩ := hit a d ha hd hl
    rw [← eqT] at hmem
    obtain ⟨i,hi,he⟩ := mem_image.mp hmem
    exact ⟨i,mem_range.mp hi,j,hj,he⟩
  let H : Holes k q := ⟨x,fun i hi => (spec i hi).2,
    fun a d ha hd hl => hitsN a d ha hd (by omega)⟩
  have hlength : k ≤ q*k+u := by
    have hh := Nat.mul_le_mul_right k (show 1 ≤ q by omega)
    simp only [Nat.one_mul] at hh
    omega
  obtain ⟨i,hi,j,hj,he⟩ := hitsN (q*k+u-k+1) 1 (by omega) (by decide)
    (by simp only [Nat.mul_one]; omega)
  refine ⟨H,?_,hitsN⟩
  change q*k+u < x (q-1)+k
  rcases eq_or_lt_of_le (show i ≤ q-1 by omega) with h | h
  · rw [h] at he
    simp only [Nat.mul_one] at he
    omega
  · have ht := lt i (q-1) h (by omega)
    simp only [Nat.mul_one] at he
    omega

def GoodStep (q t : ℕ) : Prop := ∀ d, 0 < d → d ≤ q → d.Coprime t

theorem goodStep_of_rough {q t : ℕ} (h : ∀ d, 2 ≤ d → d ≤ q → ¬d ∣ t) :
    GoodStep q t := by
  intro d hd hdq
  by_contra hn
  obtain ⟨p,hp,hpd,hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  exact h p hp.two_le ((Nat.le_of_dvd hd hpd).trans hdq) hpt

theorem goodStep_of_extremal {k q u : ℕ} (hq : 2 ≤ q) (hqk : q < k)
    (hr : r k (q*k+u) = q*k+u-q) :
    ∃ t, 0 < t ∧ t ≤ k ∧ GoodStep q t ∧ (q-1)*(k-t)+u < k := by
  obtain ⟨H,hlast,_⟩ := holes_of_extremal_remainder (by omega) (by omega) hr
  let I := range (q-1)
  let g i := H.x (i+1)-H.x i
  let G := I.image g
  have hI : 0∈I := mem_range.mpr (by omega)
  have hn : G.Nonempty := ⟨g 0,mem_image.mpr ⟨0,hI,rfl⟩⟩
  let t := G.max' hn
  obtain ⟨i,hi,he⟩ := mem_image.mp (max'_mem G hn)
  have hi' : i < q-1 := mem_range.mp hi
  have hgi : 0 < g i := Nat.sub_pos_of_lt (H.increasing (by omega : i < i+1) (by omega))
  have hbound := H.gap_le (by omega) i (by omega)
  have he' : g i = t := he
  have htk : t ≤ k := by dsimp [g] at he'; omega
  refine ⟨t,by omega,htk,?_,?_⟩
  · apply goodStep_of_rough
    intro d hd hdq
    rw [← he']
    exact H.adjacent_avoids_divisor (by omega) i d (by omega) hd hdq
  · have gaps (j : ℕ) (hj : j+1 < q) : g j ≤ t :=
      le_max' G _ (mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩)
    have accum (j : ℕ) (hj : j < q) : H.x j ≤ H.x 0+j*t := by
      induction j with
      | zero => simp
      | succ j ih =>
        have ha := ih (by omega)
        have hb := gaps j hj
        dsimp [g] at hb
        rw [Nat.succ_mul]
        omega
    have ha := accum (q-1) (by omega)
    have hf := (H.location 0 (by omega)).2
    simp only [Nat.zero_add,Nat.one_mul] at hf
    have hs : q*k=(q-1)*k+k := by
      conv_lhs => rw [show q=(q-1)+1 by omega,Nat.add_mul,Nat.one_mul]
    have hsplit : (q-1)*k=(q-1)*(k-t)+(q-1)*t := by
      conv_lhs => rw [show k=k-t+t by omega,Nat.mul_add]
    omega

theorem finite_progression_hit {a d k q u t : ℕ}
    (hk : 1 < k) (hq : 2 ≤ q) (_ht : 0 < t) (htk : t ≤ k)
    (hd : 0 < d) (hdq : d ≤ q) (hc : d.Coprime t)
    (ha : 0 < a) (hlen : a+(k-1)*d ≤ q*k+u)
    (hend : q*k+u < k+(q-1)*t+k) :
    ∃ i < q, ∃ j < k, k+i*t = a+j*d := by
  let r (z : Fin d) : Fin d := ⟨(k+z.val*t)%d,Nat.mod_lt _ hd⟩
  have hinj : Function.Injective r := by
    intro x y he
    have hm : k+x.val*t ≡ k+y.val*t [MOD d] := congrArg Fin.val he
    have hc' := Nat.ModEq.cancel_right_of_coprime hc (Nat.ModEq.add_left_cancel' k hm)
    apply Fin.ext
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using hc'
  obtain ⟨v,hv⟩ := Finite.surjective_of_injective hinj ⟨a%d,Nat.mod_lt _ hd⟩
  have hcon : k+v.val*t ≡ a [MOD d] := congrArg Fin.val hv
  have hvl := v.isLt
  let L := (q-1-v.val)/d
  let z (n : ℕ) := k+(v.val+n*d)*t
  have hz (n : ℕ) : z n ≡ a [MOD d] := by
    change (k+(v.val+n*d)*t)%d=a%d
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm d t,← Nat.mul_assoc,← Nat.add_assoc,Nat.add_mul_mod_self_right]
    exact hcon
  have reflen : (k-1)*d+d=k*d := by rw [← Nat.succ_mul]; congr 1; omega
  have last : v.val+L*d < q ∧ q ≤ v.val+L*d+d := by
    have hb := Nat.mod_add_div (q-1-v.val) d
    have hm := Nat.mod_lt (q-1-v.val) hd
    dsimp [L]
    rw [Nat.mul_comm d] at hb
    omega
  have near : q*k+u < z L+d*k := by
    have h1 := Nat.mul_le_mul_right t (show q-1 ≤ v.val+L*d+(d-1) by omega)
    have h2 := Nat.mul_le_mul_left (d-1) htk
    have h3 : (d-1)*k+k=d*k := by rw [← Nat.succ_mul]; congr 1; omega
    rw [Nat.add_mul] at h1
    dsimp [z]; omega
  have hla : a ≤ z L := by
    by_contra! hl
    obtain ⟨m,hm⟩ := (Nat.modEq_iff_dvd' hl.le).mp (hz L)
    have hm0 : 0 < m := by
      by_contra! hn
      have hmz : m=0 := by omega
      rw [hmz,Nat.mul_zero] at hm
      omega
    have hm1 := Nat.mul_le_mul_left d hm0
    simp only [Nat.mul_one] at hm1
    rw [Nat.mul_comm d k] at near
    omega
  let ex : ∃ j : ℕ, a ≤ z j := ⟨L,hla⟩
  let n := Nat.find ex
  have hn : a ≤ z n := Nat.find_spec ex
  have hnL : n ≤ L := Nat.find_min' ex hla
  have ni : v.val+n*d < q := by have := Nat.mul_le_mul_right d hnL; omega
  have upper : z n < a+k*d := by
    rcases Nat.eq_zero_or_pos n with he | hp
    · rw [he]
      have h1 := Nat.mul_le_mul_right t (show v.val ≤ d-1 by omega)
      have h2 := Nat.mul_le_mul_left (d-1) htk
      have h3 : (d-1)*k+k=d*k := by rw [← Nat.succ_mul]; congr 1; omega
      simp only [z,Nat.zero_mul,Nat.add_zero]
      rw [Nat.mul_comm d k] at h3
      omega
    · have hm : ¬a ≤ z (n-1) := Nat.find_min (p := fun j => a ≤ z j) ⟨L,hla⟩ (show n-1 < n by omega)
      have he : z n=z (n-1)+d*t := by
        calc
          z n = z ((n-1)+1) := congrArg z (by omega)
          _ = z (n-1)+d*t := by dsimp [z]; ring
      have hh := Nat.mul_le_mul_left d htk
      rw [Nat.mul_comm d k] at hh
      omega
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hn).mp (hz n).symm
  have hmem : j < k := by
    by_contra! he
    have hm := Nat.mul_le_mul_left d he
    rw [Nat.mul_comm d k] at hm
    omega
  exact ⟨_,ni,j,hmem,by change z n=a+j*d; rw [Nat.mul_comm j d]; omega⟩

theorem extremal_of_goodStep {k q u t : ℕ} (hq : 2 ≤ q) (hqk : q < k)
    (hu : u < k-q) (ht : 0 < t) (htk : t ≤ k) (hg : GoodStep q t)
    (hth : (q-1)*(k-t)+u < k) : r k (q*k+u)=q*k+u-q := by
  classical
  let H := (range q).image (fun i => k+i*t)
  let S := Icc 1 (q*k+u) \ H
  have hk : 1 < k := by omega
  have hend : q*k+u < k+(q-1)*t+k := by
    have hs : q*k=(q-1)*k+k := by
      conv_lhs => rw [show q=(q-1)+1 by omega,Nat.add_mul,Nat.one_mul]
    have hi : (q-1)*k=(q-1)*(k-t)+(q-1)*t := by
      conv_lhs => rw [show k=k-t+t by omega,Nat.mul_add]
    omega
  have sub : S ⊆ Icc 1 (q*k+u) := sdiff_subset
  have free : (S : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff hk).mpr
    rintro ⟨a,d,hd,hall⟩
    have ha : 0 < a := (mem_Icc.mp (sub (by simpa using hall 0 (by omega)))).1
    have hlen := (mem_Icc.mp (sub (hall (k-1) (by omega)))).2
    have hdq : d ≤ q := by
      by_contra! hh
      have bound := Nat.mul_le_mul_left (k-1) (show q+1 ≤ d by omega)
      have he : (k-1)*q+q=k*q := by rw [← Nat.succ_mul]; congr 1; omega
      rw [Nat.mul_add,Nat.mul_one] at bound
      rw [Nat.mul_comm k q] at he
      omega
    obtain ⟨i,hi,j,hj,he⟩ := finite_progression_hit hk hq ht htk hd hdq
      (hg d hd hdq) ha hlen hend
    have hn := (mem_sdiff.mp (hall j hj : a+j*d∈S)).2
    exact hn (mem_image.mpr ⟨i,mem_range.mpr hi,he⟩)
  have hcard := card_le_card_sdiff_add_card (s := Icc 1 (q*k+u)) (t := H)
  change (Icc 1 (q*k+u)).card ≤ S.card+H.card at hcard
  have hn : (Icc 1 (q*k+u)).card=q*k+u := by simp
  have hH : H.card ≤ q := by simpa [H] using
    (card_image_le (s := range q) (f := fun i => k+i*t))
  have lo := card_le_r sub free
  have up := block_upper k (q*k+u) hk
  have hdv : (q*k+u)/k=q := by
    rw [Nat.mul_comm q k,Nat.mul_add_div (by omega : 0 < k),Nat.div_eq_of_lt (by omega : u < k),Nat.add_zero]
  rw [hdv] at up
  omega

noncomputable def largestGoodStep (q k : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (GoodStep q) k

theorem rectangular_saturation {k q u : ℕ} (hq : 2 ≤ q) (hqk : q < k) (hu : u < k-q) :
    r k (q*k+u)=q*k+u-q ↔ (q-1)*(k-largestGoodStep q k) ≤ k-1-u := by
  classical
  let P := largestGoodStep q k
  have one : GoodStep q 1 := by intro d _ _; simp
  have hPk : P ≤ k := Nat.findGreatest_le k
  have hP1 : 1 ≤ P := Nat.le_findGreatest (by omega : 1 ≤ k) one
  have hP : GoodStep q P := Nat.findGreatest_spec (by omega : 1 ≤ k) one
  change _ ↔ (q-1)*(k-P) ≤ k-1-u
  constructor
  · intro hr
    obtain ⟨t,_,htk,hg,hs⟩ := goodStep_of_extremal hq hqk hr
    have htP : t ≤ P := Nat.le_findGreatest htk hg
    have hmul := Nat.mul_le_mul_left (q-1) (show k-P ≤ k-t by omega)
    omega
  · intro hb
    exact extremal_of_goodStep hq hqk hu (by omega : 0 < P) hPk hP (by omega)

end Erdos142Mersenne
#print axioms Erdos142Mersenne.rectangular_saturation

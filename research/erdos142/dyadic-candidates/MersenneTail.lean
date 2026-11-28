import MersenneSaturation

/-! The additional large-step obstruction when the last interval block is sufficiently long. -/

namespace Erdos142Mersenne

open Erdos142 Finset OMA.R_Erdos142_erdos_142_variants_lower_R3

theorem next_dvd_of_bad {q t : ℕ} (g : GoodStep q t) (bad : ¬(q+1).Coprime t) :
    q+1 ∣ t := by
  obtain ⟨p,hp,hpq,hpt⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have hpq' := Nat.le_of_dvd (by omega : 0 < q+1) hpq
  have hgt : q < p := by
    by_contra! h
    exact (hp.coprime_iff_not_dvd.mp (g p hp.pos h)) hpt
  simpa [show p=q+1 by omega] using hpt

theorem gap_segment {X : ℕ → ℕ} {q t : ℕ}
    (G : ∀ i, i+1 < q → X (i+1) ≤ X i+t) (i n : ℕ) (h : i+n < q) :
    X (i+n) ≤ X i+n*t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have z := G (i+n) (by omega)
    have f := ih (by omega)
    rw [Nat.succ_mul]
    rw [show i+(n+1)=i+n+1 by omega]
    omega

theorem hole_endpoint_bounds {k q u t : ℕ} (H : Holes k q) (hq : 2 ≤ q)
    (last : q*k+u < H.x (q-1)+k)
    (gap : ∀ i, i+1 < q → H.x (i+1) ≤ H.x i+t) (i : ℕ) (hi : i < q) :
    H.x i ≤ k+i*t ∧ q*k+u < H.x i+(q-1-i)*t+k := by
  have fst := (H.location 0 (by omega)).2
  simp only [Nat.zero_add,Nat.one_mul] at fst
  have pre := gap_segment gap 0 i (by simpa using hi)
  simp only [Nat.zero_add] at pre
  have suf := gap_segment gap i (q-1-i) (by omega)
  rw [show i+(q-1-i)=q-1 by omega] at suf
  omega

theorem large_step_bound {a d k q u : ℕ} (hqk : q < k) (hu : u < k)
    (ha : 0 < a) (hlen : a+(k-1)*d ≤ q*k+u) : d ≤ q+1 := by
  by_contra! hh
  have hmul := Nat.mul_le_mul_left (k-1) (show q+2 ≤ d by omega)
  have he : (k-1)*q+q=q*k := by rw [← Nat.succ_mul,Nat.mul_comm q k]; congr 1; omega
  rw [Nat.mul_add] at hmul
  omega

theorem tail_necessity {k q u : ℕ} (hq : 2 ≤ q) (hqk : q < k)
    (hu : u < k) (htail : k-q ≤ u) (hr : r k (q*k+u)=q*k+u-q) :
    GoodStep (q+1) k ∨
      (u=k-q ∧ GoodStep q (k-1) ∧ q+1 ∣ k-1) := by
  have hk : 1 < k := by omega
  obtain ⟨H,hlast,hit⟩ := holes_of_extremal_remainder hk (by omega) hr
  have prod : (k-1)*(q+1)+q+1=q*k+k := by
    rw [Nat.mul_add,Nat.mul_one]
    have hz : (k-1)*q+q=q*k := by rw [← Nat.succ_mul,Nat.mul_comm q k]; congr 1; omega
    omega
  obtain ⟨i,hi,j,hj,hmeet⟩ := hit 1 (q+1) (by decide) (by omega) (by omega)
  by_cases gk : GoodStep q k
  · left
    intro d hd hdq
    rcases eq_or_lt_of_le hdq with he | hl
    · subst d
      by_contra bad
      have hdiv := next_dvd_of_bad gk bad
      obtain ⟨b,hb⟩ := hdiv
      have ⟨up,lo⟩ := hole_endpoint_bounds H hq hlast (H.gap_le hk) i hi
      have qsplit : q*k=(q-1-i)*k+(i+1)*k := by rw [← Nat.add_mul]; congr 1; omega
      have hlow : i*k+u < H.x i := by
        rw [Nat.add_mul,Nat.one_mul] at qsplit; omega
      have htop := (H.location i hi).2
      have hdv : q+1 ∣ (i+1)*k := dvd_mul_of_dvd_right ⟨b,hb⟩ _
      obtain ⟨l,hl'⟩ := hdv
      have hnear : (i+1)*k < H.x i+(q+1) := by
        rw [Nat.add_mul,Nat.one_mul]; omega
      have hlarge : j < l := by
        by_contra! hle
        have hm := Nat.mul_le_mul_left (q+1) hle
        rw [Nat.mul_comm (q+1) j] at hm
        omega
      have hm := Nat.mul_le_mul_left (q+1) (show j+1 ≤ l by omega)
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (q+1) j] at hm
      have hgap : k ≤ u+q := by omega
      rw [Nat.add_mul,Nat.one_mul] at htop
      have edge : (q+1)*l ≤ H.x i+(q-1) := by
        rw [← hl',Nat.add_mul,Nat.one_mul]; omega
      omega
    · exact gk d hd (by omega)
  · right
    obtain ⟨t,ht,htk,hgood,small⟩ := goodStep_of_extremal hq hqk hr
    have hlt : t < k := by
      rcases eq_or_lt_of_le htk with he | he
      · exact (gk (he ▸ hgood)).elim
      · exact he
    have hgap : k-t=1 := by
      by_contra hne
      have hh := Nat.mul_le_mul_left (q-1) (show 2 ≤ k-t by omega)
      omega
    have ht' : t=k-1 := by omega
    rw [hgap,Nat.mul_one] at small
    have ub : u=k-q := by omega
    refine ⟨ub,ht' ▸ hgood,?_⟩
    have tighter (v : ℕ) (hv : v+1 < q) : H.x (v+1) ≤ H.x v+(k-1) := by
      have bd := H.gap_le hk v hv
      have hh := goodStep_of_rough (fun d hd hdq =>
        H.adjacent_avoids_divisor hk v d hv hd hdq)
      by_contra! hn
      have he : H.x (v+1)-H.x v=k := by omega
      exact gk (he ▸ hh)
    have ⟨up,lo⟩ := hole_endpoint_bounds H hq hlast tighter i hi
    have join' : (q-1-i)*(k-1)+i*(k-1)=(q-1)*(k-1) := by
      rw [← Nat.add_mul]; congr 1; omega
    have mulq : (q-1)*(k-1)+(q-1)+k=q*k := by
      rw [← Nat.mul_succ,show (k-1).succ=k by omega,← Nat.succ_mul]
      congr 1; omega
    have exactHole : H.x i=k+i*(k-1) := by omega
    have he : (i+1)*(k-1)=j*(q+1) := by rw [Nat.add_mul,Nat.one_mul]; omega
    apply next_dvd_of_bad (ht' ▸ hgood)
    intro cop
    have dvdprod : q+1 ∣ (i+1)*(k-1) := he ▸ dvd_mul_left _ _
    have di : q+1 ∣ i+1 := cop.dvd_of_dvd_mul_right dvdprod
    have := Nat.le_of_dvd (by omega : 0 < i+1) di
    omega

theorem extremal_of_hitting_grid {k q u t : ℕ} (hk : 1 < k) (hu : u < k)
    (hit : ∀ a d, 0 < a → 0 < d → a+(k-1)*d ≤ q*k+u →
      ∃ i < q, ∃ j < k, k+i*t=a+j*d) : r k (q*k+u)=q*k+u-q := by
  classical
  let T := (range q).image (fun i => k+i*t)
  let S := Icc 1 (q*k+u) \ T
  have sub : S ⊆ Icc 1 (q*k+u) := sdiff_subset
  have free : (S : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff hk).mpr
    rintro ⟨a,d,hd,hall⟩
    have ha : 0 < a := (mem_Icc.mp (sub (by simpa using hall 0 (by omega)))).1
    have hlen := (mem_Icc.mp (sub (hall (k-1) (by omega)))).2
    obtain ⟨i,hi,j,hj,he⟩ := hit a d ha hd hlen
    exact (mem_sdiff.mp (hall j hj : a+j*d∈S)).2 (mem_image.mpr ⟨i,mem_range.mpr hi,he⟩)
  have hcard := card_le_card_sdiff_add_card (s := Icc 1 (q*k+u)) (t := T)
  change (Icc 1 (q*k+u)).card ≤ S.card+T.card at hcard
  have hn : (Icc 1 (q*k+u)).card=q*k+u := by simp
  have hT : T.card ≤ q := by simpa [T] using (card_image_le (s := range q) (f := fun i => k+i*t))
  have lo := card_le_r sub free
  have up := block_upper k (q*k+u) hk
  have hdv : (q*k+u)/k=q := by
    rw [Nat.mul_comm q k,Nat.mul_add_div (by omega : 0 < k),Nat.div_eq_of_lt hu,Nat.add_zero]
  rw [hdv] at up
  omega

theorem residue_zero {k d a : ℕ} (hk : 0 < k) (gc : k.Coprime d) :
    ∃ j < k, k ∣ a+j*d := by
  let f (x : Fin k) : Fin k := ⟨(a+x.val*d)%k,Nat.mod_lt _ hk⟩
  have hi : Function.Injective f := by
    intro x y he
    have hm : a+x.val*d ≡ a+y.val*d [MOD k] := congrArg Fin.val he
    have hc := Nat.ModEq.cancel_right_of_coprime gc (Nat.ModEq.add_left_cancel' a hm)
    apply Fin.ext
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using hc
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective hi ⟨0,hk⟩
  exact ⟨j,j.isLt,Nat.dvd_of_mod_eq_zero (congrArg Fin.val hj)⟩

theorem tail_saturation {k q u : ℕ} (hq : 2 ≤ q) (hqk : q < k)
    (hu : u < k) (htail : k-q ≤ u) :
    r k (q*k+u)=q*k+u-q ↔ GoodStep (q+1) k ∨
        (u=k-q ∧ GoodStep q (k-1) ∧ q+1 ∣ k-1) := by
  refine ⟨tail_necessity hq hqk hu htail,?_⟩
  have hk : 1 < k := by omega
  rintro (g | ⟨hut,g,dvd⟩)
  · apply extremal_of_hitting_grid (t := k) hk hu
    intro a d ha hd hl
    have hdq := large_step_bound hqk hu ha hl
    obtain ⟨j,hj,m,hm⟩ := residue_zero (by omega : 0 < k) (g d hd hdq).symm (a := a)
    have hupper := Nat.mul_le_mul_right d (show j ≤ k-1 by omega)
    have hm0 : 0 < m := by
      by_contra! h
      have he : m=0 := by omega
      rw [he,Nat.mul_zero] at hm
      omega
    have hmq : m ≤ q := by
      by_contra! h
      have hb := Nat.mul_le_mul_left k (show q+1 ≤ m by omega)
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm k q] at hb
      omega
    refine ⟨m-1,by omega,j,hj,?_⟩
    rw [hm,Nat.mul_comm k m]
    have hx : (m-1)*k+k=m*k := by rw [← Nat.succ_mul]; congr 1; omega
    omega
  · apply extremal_of_hitting_grid (t := k-1) hk hu
    intro a d ha hd hl
    have hdq := large_step_bound hqk hu ha hl
    have hend : q*k+u < k+(q-1)*(k-1)+k := by
      have he : (q-1)*(k-1)+(q-1)+k=q*k := by
        rw [← Nat.mul_succ,show (k-1).succ=k by omega,← Nat.succ_mul]
        congr 1; omega
      omega
    rcases eq_or_lt_of_le hdq with h | h
    · subst d
      have hz : (k-1)*(q+1)+q+1=q*k+k := by
        rw [Nat.mul_add,Nat.mul_one]
        have he : (k-1)*q+q=q*k := by rw [← Nat.succ_mul,Nat.mul_comm q k]; congr 1; omega
        omega
      have ha' : a=1 := by omega
      obtain ⟨j,hj⟩ := dvd
      have hjk : j < k := by
        have hb := Nat.mul_le_mul_right j (show 1 ≤ q+1 by omega)
        simp only [Nat.one_mul] at hb
        omega
      refine ⟨0,by omega,j,hjk,?_⟩
      simp only [Nat.zero_mul,Nat.add_zero]
      rw [Nat.mul_comm j (q+1)]
      omega
    · exact finite_progression_hit hk hq (by omega) (by omega) hd (by omega)
        (g d hd (by omega)) ha hl hend

end Erdos142Mersenne
#print axioms Erdos142Mersenne.tail_saturation

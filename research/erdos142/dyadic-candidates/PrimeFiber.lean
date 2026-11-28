import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3
import Mathlib

/-! Prime fibers for the density comparison, using the interval partition lemmas
in @mucoucah's reduction. -/
namespace Erdos142PrimeFiber
open Erdos142 Finset OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- In a short arc, an equality of two midpoint sums modulo p is integral. -/
theorem short_midpoint {p L x y z : ℕ} (hL : 2*L < p) (hx : x≤L) (hy : y≤L) (hz : z≤L)
    (he : (x : ZMod p) + z = 2*y) : x+z=2*y := by
  have hs : ((x+z:ℕ) : ZMod p) = ((2*y:ℕ):ZMod p) := by simpa using he
  have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hs
  simpa only [Nat.mod_eq_of_lt (by omega : x+z<p), Nat.mod_eq_of_lt (by omega : 2*y<p)] using hm

/-- Cast a finite four-term-free subset of a short integer interval to its
cyclic version. The modulus may be composite. -/
theorem short_cyclic {p L : ℕ} (hL : 2*L < p) (A : Finset ℕ)
    (hA : A ⊆ Icc 1 L) (hf : (A : Set ℕ).IsAPOfLengthFree 4) :
    let S := A.image (fun x : ℕ => (x : ZMod p))
    S.card=A.card ∧
      ∀ a d : ZMod p, (∀ i:ℕ, i<4 → a+(i:ZMod p)*d∈S) → d=0 := by
  classical
  intro S
  have bound {x} (hx : x∈A) : x≤L := (mem_Icc.mp (hA hx)).2
  refine ⟨Finset.card_image_of_injOn (fun x hx y hy h => ?_),?_⟩
  · have hm := (ZMod.natCast_eq_natCast_iff' x y p).mp h
    simpa only [Nat.mod_eq_of_lt (by have := bound hx; omega : x<p),
      Nat.mod_eq_of_lt (by have := bound hy; omega : y<p)] using hm
  · intro a d hall
    obtain ⟨x,hx,ex⟩ := mem_image.mp (hall 0 (by decide))
    obtain ⟨y,hy,ey⟩ := mem_image.mp (hall 1 (by decide))
    obtain ⟨z,hz,ez⟩ := mem_image.mp (hall 2 (by decide))
    obtain ⟨w,hw,ew⟩ := mem_image.mp (hall 3 (by decide))
    norm_num at ex ey ez ew
    have h₁ := short_midpoint hL (bound hx) (bound hy) (bound hz)
      (by rw [ex,ey,ez]; ring)
    have h₂ := short_midpoint hL (bound hy) (bound hz) (bound hw)
      (by rw [ey,ez,ew]; ring)
    have free := (apFree_iff (by decide : 1<4)).mp hf
    have forward {u v r t : ℕ} (hu : u∈A) (hv : v∈A) (hr : r∈A) (ht : t∈A)
        (h₁ : u+r=2*v) (h₂ : v+t=2*r) (inc : u<v) : False := by
      apply free
      refine ⟨u,v-u,by omega,?_⟩
      intro i hi
      change u+i*(v-u)∈A
      interval_cases i <;> first | (convert hu using 1; omega) | (convert hv using 1; omega) |
        (convert hr using 1; omega) | (convert ht using 1; omega)
    have hxy : x=y := by
      rcases lt_trichotomy x y with lt|eq|gt
      · exact (forward hx hy hz hw h₁ h₂ lt).elim
      · exact eq
      · exact (forward hw hz hy hx (by omega) (by omega) (by omega)).elim
    rw [← hxy, ex] at ey
    exact (add_left_cancel (show a+d=a+0 by simpa using ey.symm) : d=0)

/-- A cyclically four-free fiber retaining a constant fraction of the true extremal density. -/
theorem prime_fiber_large (n p : ℕ) (hp : 8 ≤ p) (hn : p ≤ n) :
    ∃ S : Finset (ZMod p), 2≤S.card ∧
      (∀ a d : ZMod p, (∀ i:ℕ, i<4 → a+(i:ZMod p)*d∈S) → d=0) ∧
      p * r 4 n ≤ 16*n*S.card := by
  let L := p/4
  have hL : 0<L := by dsimp [L]; omega
  have small : 2*L < p := by dsimp [L]; omega
  obtain ⟨A,hA,hf,hcard⟩ := exists_maximizer (by decide : 1<4) L
  obtain ⟨card,free⟩ := short_cyclic small A hA hf
  have pairfree : ((Icc 1 2 : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 := by
    apply (apFree_iff (by decide : 1<4)).mpr
    rintro ⟨a,d,hd,terms⟩
    have h₀ := (mem_Icc.mp (terms 0 (by decide))).1
    have h₃ := (mem_Icc.mp (terms 3 (by decide))).2
    omega
  have hcard2 := card_le_r (S:=Icc 1 2) (N:=2) (k:=4) (by rfl) pairfree
  norm_num [Nat.card_Icc] at hcard2
  have two : 2 ≤ r 4 L := hcard2.trans (r_mono (by decide : 1<4) (by dsimp [L]; omega))
  refine ⟨A.image _,by rw [card,←hcard]; exact two,free,?_⟩
  rw [card,←hcard]
  let t := n/L+1
  have cover : n≤t*L := by
    have hnmod := Nat.mod_lt n hL
    have hh := Nat.mod_add_div n L
    dsimp [t]
    rw [Nat.add_mul,Nat.mul_comm (n/L)]
    omega
  have upper := (r_mono (by decide : 1<4) cover).trans (r_mul_le (by decide : 1<4) L t)
  have ht : t*L ≤ 2*n := by
    have hdiv := Nat.div_mul_le_self n L
    dsimp [t]
    rw [Nat.add_mul]
    have : L≤n := (Nat.div_le_self _ _).trans hn
    omega
  have hpL : p ≤ 8*L := by dsimp [L]; omega
  calc
    _ ≤ p * (t*r 4 L) := Nat.mul_le_mul_left _ upper
    _ ≤ (8*L)*(t*r 4 L) := Nat.mul_le_mul_right _ hpL
    _ = 8*(t*L)*r 4 L := by ring
    _ ≤ 16*n*r 4 L := Nat.mul_le_mul_right _ (by omega)

theorem prime_fiber (n p : ℕ) (hp : 8 ≤ p) (hn : p ≤ n) :
    ∃ S : Finset (ZMod p),
      (∀ a d : ZMod p, (∀ i:ℕ, i<4 → a+(i:ZMod p)*d∈S) → d=0) ∧
      p * r 4 n ≤ 16*n*S.card := by
  obtain ⟨S,_,hf,cap⟩ := prime_fiber_large n p hp hn
  exact ⟨S,hf,cap⟩

/-- The prime can be fitted to the modulus window required by the official geometric lift. -/
theorem bertrand_scale (n K b : ℕ) (hK : 0<K) (hb : 0<b)
    (hn : 4*K*b*max b 32 ≤ n) :
    ∃ p, p.Prime ∧ b.Coprime p ∧ 32≤p ∧ 2*K*(b*p)≤n ∧ n≤16*K*(b*p) := by
  let q := n/(4*K*b)
  have hpos : 0<4*K*b := by positivity
  have hq : max b 32 ≤ q := by
    apply (Nat.le_div_iff_mul_le hpos).mpr
    simpa [Nat.mul_comm] using hn
  obtain ⟨p,hprime,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul q (by omega)
  have hbq : b≤q := (le_max_left _ _).trans hq
  have cop := hprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hb (hbq.trans_lt hlo))
  refine ⟨p,hprime,cop.symm,by omega,?_,?_⟩
  · have hmul := Nat.mul_le_mul_left (2*K*b) hhi
    have hdiv := Nat.div_mul_le_self n (4*K*b)
    change q*(4*K*b)≤n at hdiv
    calc
      _ = (2*K*b)*p := by ring
      _ ≤ (2*K*b)*(2*q) := hmul
      _ = q*(4*K*b) := by ring
      _ ≤ n := hdiv
  · have h : n < p*(4*K*b) := (Nat.div_lt_iff_lt_mul hpos).mp hlo
    calc
      _ ≤ p*(4*K*b) := h.le
      _ = 4*(K*(b*p)) := by ring
      _ ≤ 16*K*(b*p) := by nlinarith
end Erdos142PrimeFiber
#print axioms Erdos142PrimeFiber.prime_fiber
#print axioms Erdos142PrimeFiber.bertrand_scale

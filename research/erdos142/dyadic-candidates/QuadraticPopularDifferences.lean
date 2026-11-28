import FormalConjectures.ErdosProblems.«142»
import Mathlib

/-! Uniformly popular integer differences in long progression-free sets.

For every sufficiently large n and all k≥5, the same k-term-progression-free
subset of [1,n] has at least rₖ(n)²/(1024000000 n) starts at every difference
up to n/2, and has at least rₖ(n)/32000 elements. Every k-free subset has a
difference in [1,n/2] with at most rₖ(n)²/n starts. The final theorem is
`Erdos142QuadraticInterval.sharp_one`. Its only non-Mathlib import is the problem
definition from Formal Conjectures. -/

-- Interval extremal lemmas from @mucoucah's merged lower.R3 reduction.
namespace Erdos142IntervalExtremal

open Asymptotics Erdos142 Filter
open scoped Topology

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

lemma r_mono {k : ℕ} (hk : 1 < k) : Monotone (r k) := by
  intro M N hMN
  obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer hk M
  rw [hcard]
  exact card_le_r (hS.trans (Finset.Icc_subset_Icc_right hMN)) hf

lemma r_add_le {k : ℕ} (hk : 1 < k) (M N : ℕ) :
    r k (M + N) ≤ r k M + r k N := by
  obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer hk (M + N)
  let L := S.filter (· ≤ M)
  let R := S.filter (fun x => ¬ x ≤ M)
  let U := (Finset.Icc 1 N).filter (fun x => M + x ∈ S)
  have hL : L.card ≤ r k M := by
    apply card_le_r
    · intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hxS)).1, hxM⟩
    · exact fun T hT hAP => hf T (hT.trans (Finset.filter_subset _ _)) hAP
  have hU : U.card ≤ r k N := by
    apply card_le_r (Finset.filter_subset _ _)
    rw [apFree_iff hk] at hf ⊢
    rintro ⟨a, d, hd, h⟩
    refine hf ⟨M + a, d, hd, fun i hi => ?_⟩
    change M + a + i * d ∈ S
    simpa only [add_assoc] using (Finset.mem_filter.mp (h i hi)).2
  have hR : R.card ≤ U.card := by
    apply Finset.card_le_card_of_injOn (fun x => x - M)
    · intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      have hxN := (Finset.mem_Icc.mp (hS hxS)).2
      change x - M ∈ U
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        by rwa [show M + (x - M) = x by omega]⟩
    · intro x hx y hy he
      have hxM := (Finset.mem_filter.mp hx).2
      have hyM := (Finset.mem_filter.mp hy).2
      change x - M = y - M at he
      omega
  calc
    r k (M + N) = L.card + R.card := hcard.trans
      (Finset.card_filter_add_card_filter_not (s := S) (· ≤ M)).symm
    _ ≤ r k M + r k N := Nat.add_le_add hL (hR.trans hU)

lemma r_mul_le {k : ℕ} (hk : 1 < k) (N q : ℕ) : r k (q * N) ≤ q * r k N := by
  induction q with
  | zero =>
    simp only [zero_mul]
    obtain ⟨S, hS, -, hcard⟩ := exists_maximizer hk 0
    rw [hcard]
    simpa using Finset.card_le_card hS
  | succ q ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (r_add_le hk (q * N) N).trans (Nat.add_le_add_right ih _)

end Erdos142IntervalExtremal

namespace Erdos142FiberCRT
open Finset
open scoped Classical

def free {V : Type*} [CommRing V] (k : ℕ) (T : Finset V) : Prop :=
  ∀ a d : V, (∀ i : ℕ, i<k → a+(i:V)*d∈T) → d=0

noncomputable def starts {V : Type*} [Add V] (A B : Finset V) (h : V) : Finset V :=
  A.filter fun x => x+h∈B

theorem starts_mem {V : Type*} [Add V] (A B : Finset V) (x h : V) :
    x∈starts A B h ↔ x∈A ∧ x+h∈B := by simp [starts]

theorem starts_card_le {V : Type*} [Add V] (A B : Finset V) (h : V) :
    (starts A B h).card≤A.card := card_filter_le _ _

end Erdos142FiberCRT

namespace Erdos142AffineSampling

open Finset
variable {F : Type*} [Field F] [Fintype F]

def ev (ab : F × F) (x : F) := ab.1*x+ab.2

def atOne (x : F) : (F × F) ≃ (F × F) where
  toFun u := (u.1,ev u x)
  invFun b := (b.1,b.2-b.1*x)
  left_inv := by intro u; ext <;> simp [ev]
  right_inv := by intro u; ext <;> simp [ev]

def atTwo (x y : F) (xy : x≠y) : (F × F) ≃ (F × F) where
  toFun u := (ev u x, ev u y)
  invFun w := let a := (w.2-w.1)/(y-x); (a,w.1-a*x)
  left_inv := by
    rintro ⟨a,b⟩
    have hy : y-x≠0 := sub_ne_zero.mpr xy.symm
    ext <;> dsimp [ev] <;> field_simp <;> ring
  right_inv := by
    rintro ⟨a,b⟩
    have hy : y-x≠0 := sub_ne_zero.mpr xy.symm
    ext <;> dsimp [ev] <;> field_simp <;> ring

theorem sum_one (x : F) (f : F → ℝ) :
    ∑ u : F × F, f (ev u x) = Fintype.card F * ∑ z : F, f z := by
  calc
    _ = ∑ w : F × F, f w.2 := (atOne x).sum_comp (fun w => f w.2)
    _ = _ := by simp [Fintype.sum_prod_type]

theorem sum_two {x y : F} (xy : x≠y) (f g : F → ℝ) :
    ∑ u : F × F, f (ev u x)*g (ev u y) = (∑ z : F, f z) * ∑ w : F, g w := by
  calc
    _ = ∑ w : F × F, f w.1 * g w.2 := (atTwo x y xy).sum_comp (fun w => f w.1 * g w.2)
    _ = _ := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

noncomputable def indicator (S : Finset F) (x : F) : ℝ := by
  classical
  exact if x∈S then 1 else 0

omit [Field F] in
theorem sum_indicator (S : Finset F) : ∑ x : F, indicator S x = (S.card : ℝ) := by
  classical
  simp [indicator]

/-- The selected fiber is empty at zero slope and is an invertible affine
preimage at every other slope. -/
noncomputable def active (S : Finset F) (u : F × F) (x : F) : ℝ := by
  classical
  exact if u.1=0 then 0 else indicator S (ev u x)

omit [Field F] [Fintype F] in
theorem indicator_sq (S : Finset F) (x : F) : indicator S x ^ 2 = indicator S x := by
  classical
  by_cases h : x∈S <;> simp [indicator,h]

theorem sum_active (S : Finset F) (x : F) :
    ∑ u : F × F, active S u x = ((Fintype.card F : ℝ)-1)*S.card := by
  classical
  have split (u : F × F) : active S u x =
      indicator S (ev u x) - (if u.1=0 then indicator S u.2 else 0) := by
    by_cases h : u.1=0 <;> simp [active,h,ev]
  simp only [split,sum_sub_distrib,sum_one,sum_indicator]
  simp [Fintype.sum_prod_type,sub_mul,sum_indicator]

theorem sum_active_two (S : Finset F) {x y : F} (hne : x≠y) :
    ∑ u : F × F, active S u x * active S u y = (S.card : ℝ)^2 - S.card := by
  classical
  have split (u : F × F) :
      active S u x * active S u y = indicator S (ev u x) * indicator S (ev u y) -
        (if u.1=0 then indicator S u.2 else 0) := by
    by_cases h : u.1=0
    · simp [active,h,ev,← sq,indicator_sq]
    · simp [active,h]
  simp only [split,sum_sub_distrib,sum_two hne,sum_indicator]
  simp [Fintype.sum_prod_type,sum_indicator,pow_two]

end Erdos142AffineSampling

/- Behrend provides the room for all auxiliary prime and sampling parameters. -/
namespace Erdos142DensityFloor
open Erdos142 Finset Erdos142IntervalExtremal

theorem roth_le_four (N : ℕ) : rothNumberNat N ≤ r 4 N := by
  classical
  obtain ⟨A,ha,hc,hf⟩ := rothNumberNat_spec N
  let S := A.map (addLeftEmbedding 1)
  have hs : S.card = rothNumberNat N := by simpa [S] using hc
  rw [←hs]
  apply card_le_r
  · rintro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    have hb := mem_range.mp (ha hy)
    change 1+y∈Icc 1 N
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · rw [apFree_iff (by decide : 1<4)]
    rintro ⟨x,d,hd,hap⟩
    have term (i : ℕ) (hi : i<4) : ∃ b∈A, 1+b=x+i*d := mem_map.mp (hap i hi)
    obtain ⟨a,ha,ea⟩ := term 0 (by decide)
    obtain ⟨b,hb,eb⟩ := term 1 (by decide)
    obtain ⟨c,hc,ec⟩ := term 2 (by decide)
    simp only [zero_mul,one_mul,add_zero] at ea eb
    have he := hf ha hb hc (by omega)
    omega

/-- Any fixed multiple of the sixteenth power of reciprocal extremal
density eventually fits inside the interval length. This uses only Behrend. -/
theorem eventual_room (C : ℝ) (hC : 1≤C) : ∃ n₀:ℕ, ∀ n≥n₀,
    1<n ∧ 0<(r 4 n:ℝ) ∧ 1≤(n:ℝ)/r 4 n ∧ C*((n:ℝ)/r 4 n)^16<n := by
  have cp : 0<C := lt_of_lt_of_le zero_lt_one hC
  let B := 66+Real.log C
  have cL : 0≤Real.log C := Real.log_nonneg hC
  have posB : 0≤B := by dsimp [B]; linarith
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (Real.exp (B^2)+2)
  refine ⟨n₀,?_⟩
  intro n hn
  have nr : (n₀:ℝ)≤n := by exact_mod_cast hn
  have ne : Real.exp (B^2)<(n:ℝ) := by linarith
  have ng : 1<(n:ℝ) := by linarith [Real.exp_pos (B^2)]
  have np : 0<(n:ℝ) := by linarith
  have hl : B^2 < Real.log (n:ℝ) := (Real.lt_log_iff_exp_lt np).mpr ne
  have logpos := Real.log_nonneg ng.le
  let q := Real.sqrt (Real.log (n:ℝ))
  have qs : q^2 = Real.log (n:ℝ) := Real.sq_sqrt logpos
  have hq : B<q := by
    have := Real.sqrt_nonneg (Real.log (n:ℝ))
    dsimp [q] at *
    nlinarith
  have qaq : Real.log C+64*q < Real.log (n:ℝ) := by
    dsimp [B] at hq
    nlinarith [mul_nonneg (show 0≤q-1 by linarith) (show 0≤q-64 by linarith)]
  have root : (n:ℝ)*Real.exp (-4*q) ≤ (r 4 n:ℝ) :=
    (Behrend.roth_lower_bound (N:=n)).trans (by exact_mod_cast roth_le_four n)
  have rp : 0<(r 4 n:ℝ) := lt_of_lt_of_le (mul_pos np (Real.exp_pos _)) root
  have hu : (n:ℝ)/r 4 n ≤ Real.exp (4*q) := by
    apply (div_le_iff₀ rp).mpr
    rw [show -4*q=-(4*q) by ring,Real.exp_neg] at root
    calc
      _ = Real.exp (4*q)*((n:ℝ)*(Real.exp (4*q))⁻¹) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left root (Real.exp_nonneg _)
  obtain ⟨A,hA,_,ha⟩ := exists_maximizer (by decide : 1<4) n
  have rr : r 4 n≤n := by simpa [ha] using card_le_card hA
  refine ⟨by exact_mod_cast ng,rp,(one_le_div rp).mpr (by exact_mod_cast rr),?_⟩
  calc
    _ ≤ C*(Real.exp (4*q))^16 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 16) cp.le
    _ = Real.exp (Real.log C+64*q) := by
      have eq : 64*q = ((16:ℕ):ℝ)*(4*q) := by norm_num; ring
      rw [eq,Real.exp_add,Real.exp_log cp,Real.exp_nat_mul]
    _ < n := (Real.lt_log_iff_exp_lt np).mp qaq

end Erdos142DensityFloor

/- A four-color circle mask makes every progression of length at least five monochromatic. -/

namespace Erdos142QuadraticColor

/-- Integer numerators of four centers with common denominator 25. -/
def center : Fin 4 → ℤ := ![0,1,5,6]

/-- A lift of the residue lies in the open circular interval of radius 1/400
centered at the given color. The integer lift can cross the origin. -/
def near {p : ℕ} (z : ZMod p) (j : Fin 4) : Prop :=
  ∃ t : ℤ, (t : ZMod p) = z ∧ |400*t-16*(p:ℤ)*center j| < p

/-- The difference set of the centers meets its triple modulo 25 only at zero. -/
theorem palette_rigidity : ∀ j k l m : Fin 4,
    (center j-3*center k+3*center l-center m)%25=0 → j=m ∧ k=l := by decide

private theorem round {p q : ℤ} (hp : 0 < p)
    (hlo : -8*p < 16*p*q) (hhi : 16*p*q < 8*p) : q=0 := by
  rcases lt_trichotomy q 0 with h|h|h
  · have hq : q ≤ -1 := by omega
    have := mul_le_mul_of_nonneg_left hq (show 0≤16*p by positivity)
    nlinarith
  · exact h
  · have hq : 1 ≤ q := by omega
    have := mul_le_mul_of_nonneg_left hq (show 0≤16*p by positivity)
    nlinarith

/-- The third difference of four torus values forces exact congruence of their
four centers because the total signed rounding error has magnitude below 8p. -/
theorem four_rigidity {p : ℕ} (hp : 0 < p) {a b c d : ZMod p} {i j k l : Fin 4}
    (ha : near a i) (hb : near b j) (hc : near c k) (hd : near d l)
    (h : a-3*b+3*c-d=0) : i=l ∧ j=k := by
  obtain ⟨x,hx,ex⟩ := ha
  obtain ⟨y,hy,ey⟩ := hb
  obtain ⟨z,hz,ez⟩ := hc
  obtain ⟨w,hw,ew⟩ := hd
  have dvd : (p:ℤ) ∣ x-3*y+3*z-w := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    simpa only [hx,hy,hz,hw] using h
  obtain ⟨v,hv⟩ := dvd
  let P : ℤ := center i-3*center j+3*center k-center l
  let E (t : ℤ) (f : Fin 4) := 400*t-16*(p:ℤ)*center f
  have eq : E x i-3*E y j+3*E z k-E w l = 16*(p:ℤ)*(25*v-P) := by
    dsimp [E,P]
    linear_combination 400*hv
  have bounds {t : ℤ} {f : Fin 4} (hE : |E t f| < p) : -(p:ℤ) < E t f ∧ E t f < p :=
    abs_lt.mp hE
  obtain ⟨x₀,x₁⟩ := bounds ex
  obtain ⟨y₀,y₁⟩ := bounds ey
  obtain ⟨z₀,z₁⟩ := bounds ez
  obtain ⟨w₀,w₁⟩ := bounds ew
  have intp : (0:ℤ)<p := by exact_mod_cast hp
  have q := round (p:=(p:ℤ)) (q:=25*v-P) intp (by rw [←eq]; linarith) (by rw [←eq]; linarith)
  apply palette_rigidity
  change P%25=0
  omega

/-- The four input arcs are disjoint, including the arc straddling zero. -/
theorem unique_color {p : ℕ} (hp : 0<p) {z : ZMod p} {i j : Fin 4}
    (hi : near z i) (hj : near z j) : i=j :=
  (four_rigidity hp hi hj hj hj (by ring)).1

/-- The integer-lift test is exactly membership in the open radius-1/400 arc
on the real unit circle, with the canonical representative z.val/p. -/
theorem near_iff_circle {p : ℕ} [NeZero p] (z : ZMod p) (j : Fin 4) :
    near z j ↔ ∃ n : ℤ, |(z.val:ℝ)/p-(center j:ℝ)/25+n| < 1/400 := by
  have hp : 0<(p:ℝ) := by exact_mod_cast NeZero.pos p
  have hscale (n : ℤ) : |400*((z.val:ℤ)+n*p)-16*(p:ℤ)*center j| < p ↔
      |(z.val:ℝ)/p-(center j:ℝ)/25+n| < 1/400 := by
    have cast_iff : |400*((z.val:ℤ)+n*p)-16*(p:ℤ)*center j| < p ↔
        |400*((z.val:ℝ)+(n:ℝ)*p)-16*(p:ℝ)*(center j:ℝ)| < p := by norm_cast
    rw [cast_iff]
    have eq : 400*((z.val:ℝ)+(n:ℝ)*p)-16*(p:ℝ)*(center j:ℝ) =
        (400*(p:ℝ))*((z.val:ℝ)/p-(center j:ℝ)/25+n) := by field_simp; ring
    rw [eq,abs_mul,abs_of_pos (by positivity : 0<400*(p:ℝ))]
    have fac : (400*(p:ℝ))*(1/400)=p := by ring
    simpa only [fac] using
      (mul_lt_mul_iff_right₀ (show 0<400*(p:ℝ) by positivity) :
       400*(p:ℝ)*|(z.val:ℝ)/p-(center j:ℝ)/25+n| < 400*(p:ℝ)*(1/400) ↔ _)
  constructor
  · rintro ⟨t,ht,h⟩
    have dvd : (p:ℤ) ∣ t-z.val := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val,ht,sub_self]
    obtain ⟨n,hn⟩ := dvd
    refine ⟨n,(hscale n).mp ?_⟩
    rwa [show (z.val:ℤ)+n*p=t by linarith]
  · rintro ⟨n,hn⟩
    refine ⟨z.val+n*p,?_,(hscale n).mpr hn⟩
    simp

/-- The polynomial may have any leading coefficient and any lower-order terms. -/
def quadratic {p : ℕ} (A B C x : ZMod p) := A*x^2+B*x+C

/-- Along a progression, any assignment of valid interval colors is constant. -/
theorem colorRigidity {p k : ℕ} (hp : 0 < p) (hk : 5 ≤ k)
    (A B C a d : ZMod p) (j : ℕ → Fin 4)
    (colored : ∀ i < k, near (quadratic A B C (a+(i:ZMod p)*d)) (j i)) :
    ∀ i < k, j i=j 0 := by
  have four (i : ℕ) (hi : i+3<k) :
      j i=j (i+3) ∧ j (i+1)=j (i+2) := by
    apply four_rigidity hp (colored i (by omega)) (colored (i+1) (by omega))
      (colored (i+2) (by omega)) (colored (i+3) hi)
    simp only [quadratic,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    ring
  have e₀ := four 0 (by omega)
  have e₁ := four 1 (by omega)
  norm_num at e₀ e₁
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases hsmall : i < 3
    · interval_cases i <;> grind
    · have hsub : i-3+3=i := by omega
      have eq := (four (i-3) (by omega)).1
      rw [hsub] at eq
      exact eq.symm.trans (ih (i-3) (by omega) (by omega))

/-- Restrict four progression-free sets to the four quadratic color classes.
Their union is progression-free, even when the inputs are different sets. -/
theorem colored_union_free {p k : ℕ} (hp : 0<p) (hk : 5≤k)
    (A B C : ZMod p) (S : Fin 4 → Set (ZMod p))
    (hf : ∀ j, ∀ a d : ZMod p, (∀ i < k, a+(i:ZMod p)*d ∈ S j) → d=0)
    (a d : ZMod p) (hall : ∀ i < k, ∃ j : Fin 4,
      near (quadratic A B C (a+(i:ZMod p)*d)) j ∧ a+(i:ZMod p)*d ∈ S j) : d=0 := by
  classical
  let P (i : ℕ) (j : Fin 4) := near (quadratic A B C (a+(i:ZMod p)*d)) j ∧ a+(i:ZMod p)*d ∈ S j
  let J (i : ℕ) := if h : ∃ j,P i j then h.choose else 0
  have ok (i : ℕ) (hi : i < k) : P i (J i) := by
    have h : ∃ j,P i j := hall i hi
    simpa only [J,dif_pos h] using h.choose_spec
  have co := colorRigidity hp hk A B C a d J (fun i hi => (ok i hi).1)
  apply hf (J 0) a d
  intro i hi
  rw [←co i hi]
  exact (ok i hi).2

/-- At color j keep the pullback of S j under its own affine map, taking an empty
fiber when that slope is zero. -/
noncomputable def sample {p : ℕ} [NeZero p] (A B C : ZMod p)
    (S : Fin 4 → Finset (ZMod p)) (s t : Fin 4 → ZMod p) : Finset (ZMod p) := by
  classical
  exact Finset.univ.filter fun x => ∃ j, near (quadratic A B C x) j ∧ s j≠0 ∧ s j*x+t j∈S j

theorem sample_free {p k : ℕ} [Fact p.Prime] (hk : 5≤k) (A B C : ZMod p)
    (S : Fin 4 → Finset (ZMod p)) (s t : Fin 4 → ZMod p)
    (hf : ∀ j, ∀ a d : ZMod p, (∀ i < k, a+(i:ZMod p)*d∈S j) → d=0) :
    ∀ a d : ZMod p, (∀ i < k, a+(i:ZMod p)*d∈sample A B C S s t) → d=0 := by
  classical
  intro a d hall
  apply colored_union_free (Fact.out : p.Prime).pos hk A B C
    (fun j => {x | s j≠0 ∧ s j*x+t j∈S j}) _ a d
  · intro i hi
    exact (Finset.mem_filter.mp (hall i hi)).2
  · intro j a d prog
    have slope := (prog 0 (by omega)).1
    have step : s j*d=0 := by
      apply hf j (s j*a+t j) (s j*d)
      intro i hi
      have h := (prog i hi).2
      convert h using 1
      ring
    exact (mul_eq_zero.mp step).resolve_left slope

end Erdos142QuadraticColor

/- Completion of the two shifted quadratic sums on a prime field. -/
namespace Erdos142QuadraticFourier
open Finset ZMod
open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime]

theorem orthogonal (u : ZMod p) : (∑ x : ZMod p, stdAddChar (u*x)) =
    if u=0 then (p:ℂ) else 0 := by
  split_ifs with h
  · simp [h,ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar p h)

theorem norm_char (x : ZMod p) : ‖stdAddChar x‖=1 := by
  rw [stdAddChar_apply]
  exact Circle.norm_coe _

theorem conj_char (x : ZMod p) : conj (stdAddChar x)=stdAddChar (-x) := by
  exact (AddChar.starComp_apply (φ:=stdAddChar) (by rw [ZMod.ringChar_zmod_n]; exact (Fact.out : p.Prime).pos) x)

theorem norm_quadratic (A B C : ZMod p) (hA : A≠0) (h2 : (2:ZMod p)≠0) :
    ‖∑ x : ZMod p, stdAddChar (A*x^2+B*x+C)‖ = Real.sqrt p := by
  let f (x : ZMod p) := A*x^2+B*x+C
  let e (x : ZMod p) := stdAddChar (f x)
  have corr (h : ZMod p) : (∑ x, e (x+h)*conj (e x)) = if h=0 then (p:ℂ) else 0 := by
    have each (x : ZMod p) : e (x+h)*conj (e x) =
        stdAddChar (A*h^2+B*h)*stdAddChar ((2*A*h)*x) := by
      simp only [e,conj_char,←AddChar.map_add_eq_mul]
      congr 1
      dsimp [f]
      ring
    simp only [each,← Finset.mul_sum,orthogonal]
    by_cases hh : h=0
    · simp [hh]
    · rw [if_neg (mul_ne_zero (mul_ne_zero h2 hA) hh),if_neg hh,mul_zero]
  have squared : (∑ x, e x)*conj (∑ x, e x)=(p:ℂ) := by
    rw [map_sum,Finset.mul_sum]
    calc
      _ = ∑ y, ∑ x, (e x)*conj (e y) := by simp only [Finset.sum_mul]
      _ = ∑ y, ∑ h, e (y+h)*conj (e y) := by
        apply Finset.sum_congr rfl
        intro y _
        exact (Equiv.sum_comp (Equiv.addLeft y) (fun x => e x*conj (e y))).symm
      _ = (p:ℂ) := by
        rw [Finset.sum_comm]
        simp only [corr]
        simp
  have n := congrArg (fun z : ℂ => ‖z‖) squared
  simp only [norm_mul,Complex.norm_conj,Complex.norm_natCast] at n
  exact ((Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg p) (norm_nonneg _)).mpr (by simpa only [e,f,pow_two] using n.symm)).symm

theorem rectangle_freq {h : ZMod p} (hh : h≠0) (h2 : (2:ZMod p)≠0)
    (a b : ZMod p) (hab : ¬ (a=0 ∧ b=0)) :
    ‖∑ x : ZMod p, stdAddChar (a*x^2+b*(x+h)^2)‖ ≤ Real.sqrt p := by
  have eq (x:ZMod p) : a*x^2+b*(x+h)^2=(a+b)*x^2+(2*b*h)*x+b*h^2 := by ring
  simp only [eq]
  by_cases leading : a+b=0
  · have bb : b≠0 := by intro hb; simp [hb] at leading; exact hab ⟨leading,hb⟩
    simp only [leading,zero_mul,zero_add,AddChar.map_add_eq_mul,←Finset.sum_mul,orthogonal,
      if_neg (mul_ne_zero (mul_ne_zero h2 bb) hh),zero_mul,norm_zero,Real.sqrt_nonneg]
  · exact (norm_quadratic (a+b) (2*b*h) (b*h^2) leading h2).le

noncomputable def weight (B : Finset (ZMod p)) (c z : ZMod p) : ℝ :=
  ((B.filter fun u => u+(z-c) ∈ B).card:ℝ)/B.card

end Erdos142QuadraticFourier

namespace Erdos142QuadraticFourier
open Finset ZMod
open scoped ComplexConjugate
variable {p : ℕ} [Fact p.Prime]

noncomputable def raw (B : Finset (ZMod p)) (a : ZMod p) : ℂ :=
  ∑ u ∈ B, stdAddChar (a*u)

noncomputable def coeff (B : Finset (ZMod p)) (a : ZMod p) : ℝ :=
  ‖raw B a‖^2/((p:ℝ)*B.card)

theorem coeff_nonneg (B : Finset (ZMod p)) (a : ZMod p) : 0≤coeff B a := by
  dsimp [coeff]
  positivity

theorem raw_product (B : Finset (ZMod p)) (a h : ZMod p) :
    ((‖raw B a‖^2:ℝ):ℂ)*stdAddChar (a*h) =
    ∑ u ∈ B, ∑ v ∈ B, stdAddChar ((u+h-v)*a) := by
  rw [Complex.ofReal_pow,←Complex.mul_conj']
  simp only [raw,map_sum,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  simp only [conj_char,←AddChar.map_add_eq_mul]
  congr 1
  ring

theorem triple_sum (B : Finset (ZMod p)) (h : ZMod p) :
    (∑ a : ZMod p, ∑ u ∈ B, ∑ v ∈ B, stdAddChar ((u+h-v)*a)) =
      ((B.filter fun u => u+h ∈ B).card:ℂ)*p := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ u ∈ B, ∑ v ∈ B, (if u+h-v=0 then (p:ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
      simp only [orthogonal]
    _ = _ := by
      simp only [sub_eq_zero,Finset.sum_ite_eq]
      simp [← Finset.sum_filter]

theorem expansion (B : Finset (ZMod p)) (c z : ZMod p) :
    (weight B c z:ℂ) = ∑ a, (coeff B a:ℂ)*stdAddChar (a*(z-c)) := by
  simp only [weight,coeff,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  simp_rw [raw_product]
  rw [triple_sum]
  have hp : (p:ℂ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  by_cases hb : B.card=0
  · simp [hb]
  · field_simp

theorem coeff_sum (B : Finset (ZMod p)) (hs : B.Nonempty) : ∑ a, coeff B a=1 := by
  have h := expansion B 0 0
  have hc := hs.card_pos
  simp [weight, Nat.ne_of_gt hc] at h
  exact_mod_cast h.symm

theorem coeff_zero (B : Finset (ZMod p)) : coeff B 0=(B.card:ℝ)/p := by
  simp [coeff,raw]
  by_cases hb : B.card=0
  · simp [hb]
  · field_simp

end Erdos142QuadraticFourier

namespace Erdos142QuadraticFourier
open Finset ZMod
variable {p : ℕ} [Fact p.Prime]

/-- The complete shifted sum with two independent frequency labels. -/
noncomputable def response (c d h a b : ZMod p) : ℂ :=
  ∑ x, stdAddChar (a*(x^2-c)+b*((x+h)^2-d))

theorem response_bound (c d h a b : ZMod p) (hh : h≠0) (h2 : (2:ZMod p)≠0)
    (hn : ¬(a=0 ∧ b=0)) : ‖response c d h a b‖ ≤ Real.sqrt p := by
  have each (x:ZMod p) : a*(x^2-c)+b*((x+h)^2-d)=
      (-a*c-b*d)+(a*x^2+b*(x+h)^2) := by ring
  simp only [response,each,AddChar.map_add_eq_mul,←Finset.mul_sum,norm_mul,norm_char,one_mul]
  simpa only [AddChar.map_add_eq_mul] using rectangle_freq hh h2 a b hn

theorem pair_expansion (B : Finset (ZMod p)) (c d h : ZMod p) :
    (∑ x, weight B c (x^2)*weight B d ((x+h)^2):ℝ) =
    ∑ a, ∑ b, (coeff B a*coeff B b)*(response c d h a b).re := by
  let f (x a b:ZMod p) : ℂ :=
    ((coeff B a*coeff B b:ℝ):ℂ)*stdAddChar (a*(x^2-c)+b*((x+h)^2-d))
  have point (x:ZMod p) : ((weight B c (x^2)*weight B d ((x+h)^2):ℝ):ℂ) =
      ∑ a, ∑ b, f x a b := by
    rw [Complex.ofReal_mul,expansion,expansion,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp only [f,Complex.ofReal_mul,AddChar.map_add_eq_mul]
    ring
  have byfreq (a b:ZMod p) : ∑ x, f x a b =
      ((coeff B a*coeff B b:ℝ):ℂ)*response c d h a b := by
    simp only [f,response,Finset.mul_sum]
  have eq : ((∑ x, weight B c (x^2)*weight B d ((x+h)^2):ℝ):ℂ) =
      ∑ a, ∑ b, ((coeff B a*coeff B b:ℝ):ℂ)*response c d h a b := by
    simp only [Complex.ofReal_sum,point]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    simp only [byfreq]
  have rr := congrArg Complex.re eq
  simpa only [Complex.ofReal_re,Complex.re_sum,Complex.re_ofReal_mul] using rr

/-- Lower bound for the two positive quadratic windows at every nonzero shift. -/
theorem site_lower (B : Finset (ZMod p)) (hB : B.Nonempty) (c d h : ZMod p)
    (hh : h≠0) (h2 : (2:ZMod p)≠0) :
    (B.card:ℝ)^2/p-Real.sqrt p ≤ ∑ x, weight B c (x^2)*weight B d ((x+h)^2) := by
  let w := coeff B
  have lo (a b:ZMod p) :
      (if a=0 ∧ b=0 then (p:ℝ) else 0)-Real.sqrt p ≤ (response c d h a b).re := by
    split_ifs with hz
    · obtain ⟨rfl,rfl⟩ := hz
      simp [response,ZMod.card,Real.sqrt_nonneg]
    · have hr := response_bound c d h a b hh h2 hz
      have hz := Complex.re_le_norm (-(response c d h a b))
      simp only [Complex.neg_re,norm_neg] at hz
      linarith
  have bound := Finset.sum_le_sum (s:=univ) (fun a _ =>
    Finset.sum_le_sum (s:=univ) (fun b _ =>
      mul_le_mul_of_nonneg_left (lo a b) (mul_nonneg (coeff_nonneg B a) (coeff_nonneg B b))))
  rw [pair_expansion]
  apply le_trans _ bound
  have z (a b:ZMod p) :
      w a*w b*(if a=0 ∧ b=0 then (p:ℝ) else 0) =
        if a=0 then (if b=0 then w 0*w 0*p else 0) else 0 := by
    by_cases aa : a=0 <;> by_cases bb : b=0 <;> simp [aa,bb]
  change _ ≤ ∑ a, ∑ b, w a*w b*((if a=0 ∧ b=0 then (p:ℝ) else 0)-_)
  simp_rw [mul_sub,z,Finset.sum_sub_distrib]
  have sw : (∑ a, w a)=1 := coeff_sum B hB
  have tail (a:ZMod p) : (∑ b, w a*w b*Real.sqrt p)=w a*Real.sqrt p := by
    rw [←Finset.sum_mul,←Finset.mul_sum,sw,mul_one]
  simp only [tail,←Finset.sum_mul,sw,one_mul]
  simp [w,coeff_zero]
  field_simp
  rfl

end Erdos142QuadraticFourier

/- Four independent affine maps select a progression-free set with uniformly popular differences. -/

/- Exact mean and upper variance for affine pairs tested on any fixed set of starting sites. -/
namespace Erdos142ColorOverlap
open Finset Erdos142AffineSampling
open scoped BigOperators Classical

noncomputable def permutations (F : Type*) [Field F] [Fintype F] : Finset (F×F) :=
  univ.filter fun u => u.1≠0

abbrev Auto (F : Type*) [Field F] [Fintype F] := ↥(permutations F)

variable {F : Type*} [Field F] [Fintype F]

instance : Nonempty (Auto F) := ⟨⟨(1,0),by simp [permutations]⟩⟩

theorem slope (a : Auto F) : a.val.1≠0 := (mem_filter.mp a.property).2

private theorem auto_card : (Fintype.card (Auto F):ℝ) = ((Fintype.card F:ℝ)-1)*(Fintype.card F:ℝ) := by
  classical
  have eq : permutations F=(univ.erase (0:F)) ×ˢ (univ : Finset F) := by ext x; simp [permutations]
  have cp : 1≤ Fintype.card F := Fintype.card_pos
  simp [Fintype.card_coe,eq,Nat.cast_sub cp]

private theorem extend_zero (f : F×F→ℝ) (hz : ∀u : F×F, u.1=0 → f u=0) :
    (∑ a : Auto F,f a.val) = ∑ a : F×F,f a := by
  classical
  rw [(permutations F).sum_coe_sort]
  simp only [permutations,sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases ha : a.1=0 <;> simp [ha,hz]

noncomputable def density (S : Finset F) : ℝ := (S.card:ℝ)/(Fintype.card F:ℝ)

noncomputable def bit (S : Finset F) (u : Auto F) (x : F) := active S u.val x

theorem bit_eq (S : Finset F) (a : Auto F) (x : F) :
    bit S a x = if ev a.val x∈S then (1:ℝ) else 0 := by
  simp [bit,active,slope a,indicator]

private theorem bitmean (S : Finset F) (x : F) : (𝔼 a : Auto F, bit S a x) = density S := by
  have p1 : (1:ℝ)< Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α:=F)
  rw [Fintype.expect_eq_sum_div_card,auto_card]
  simp only [bit]
  rw [extend_zero (fun u => active S u x) (fun u hu => by simp [active,hu]),sum_active,density]
  field_simp [sub_ne_zero.mpr p1.ne']

private theorem bitpair (S : Finset F) {x y : F} (xy : x≠y) :
    (𝔼 a : Auto F, bit S a x * bit S a y) ≤ (density S)^2 := by
  rw [Fintype.expect_eq_sum_div_card,auto_card]
  simp only [bit]
  rw [extend_zero (fun u => active S u x * active S u y) (fun u hu => by simp [active,hu]),
    sum_active_two S xy,density,div_pow]
  let p : ℝ := Fintype.card F
  let s : ℝ := S.card
  have p1 : 1 < p := by dsimp [p]; exact_mod_cast Fintype.one_lt_card (α:=F)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have le : s ≤ p := by dsimp [s,p]; exact_mod_cast card_le_univ S
  change (s^2-s)/((p-1)*p) ≤ s^2/p^2
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_nonneg (mul_nonneg hs (by linarith : 0≤ p)) (sub_nonneg.mpr le)]

theorem pair_expect {U V : Type*} [Fintype U] [Fintype V] (f : U→ℝ) (g : V→ℝ) :
    (𝔼 a : U×V,f a.1*g a.2)=(𝔼 a : U,f a)*(𝔼 b : V,g b) := by
  rw [←univ_product_univ,expect_product]
  exact (Fintype.expect_mul_expect f g).symm

noncomputable def point (S : Finset F) (h x : F) (q : Auto F × Auto F) : ℝ :=
  bit S q.1 x * bit S q.2 (x+h)

theorem pointmean (S : Finset F) (h x : F) : (𝔼 q,point S h x q)=density S^2 := by
  simpa only [point,bitmean,pow_two] using
    pair_expect (fun a : Auto F => bit S a x) (fun a : Auto F => bit S a (x+h))

private theorem pointpair (S : Finset F) (h : F) {x y : F} (xy : x≠y) :
    (𝔼 q,point S h x q*point S h y q)≤(density S^2)^2 := by
  have nn (t v : F) : 0≤(𝔼 a : Auto F, bit S a t*bit S a v) := by
    apply expect_nonneg
    intro a _
    rw [bit_eq,bit_eq]
    split_ifs <;> norm_num
  calc
    _ = 𝔼 q : Auto F × Auto F, (bit S q.1 x*bit S q.1 y)*(bit S q.2 (x+h)*bit S q.2 (y+h)) := by
      apply expect_congr rfl
      intro q _
      dsimp [point]
      ring
    _ = (𝔼 a : Auto F,bit S a x*bit S a y)*(𝔼 a : Auto F,bit S a (x+h)*bit S a (y+h)) :=
      pair_expect (fun a : Auto F => bit S a x*bit S a y) (fun a : Auto F => bit S a (x+h)*bit S a (y+h))
    _ ≤ (density S^2)*(density S^2) :=
      mul_le_mul (bitpair S xy) (bitpair S (by simpa using xy : x+h≠y+h)) (nn (x+h) (y+h)) (sq_nonneg _)
    _ = _ := (pow_two _).symm

noncomputable def allowed (S E : Finset F) (h : F) (q : Auto F × Auto F) : Finset F :=
  E.filter fun x => ev q.1.val x∈S ∧ ev q.2.val (x+h)∈S

theorem allowed_mem (S E : Finset F) (h : F) (q : Auto F × Auto F) (x : F) :
    x∈allowed S E h q ↔ x∈E ∧ ev q.1.val x∈S ∧ ev q.2.val (x+h)∈S := by
  simp [allowed]

theorem sum_points (S E : Finset F) (h : F) (q : Auto F × Auto F) :
    ∑ x ∈ E, point S h x q = ((allowed S E h q).card:ℝ) := by
  rw [allowed,←sum_boole]
  apply sum_congr rfl
  intro x _
  simp only [point,bit_eq]
  split_ifs <;> simp_all

/-- The exact mean of the number of selected starts in E. -/
theorem mean (S E : Finset F) (h : F) :
    (𝔼 q : Auto F × Auto F, ((allowed S E h q).card:ℝ)) = E.card*density S^2 := by
  simp only [←sum_points,expect_sum_comm,pointmean,sum_const,nsmul_eq_mul]

/-- Pairwise nonpositive correlations give the claimed variance bound for every h, including zero. -/
theorem variance (S E : Finset F) (h : F) :
    (𝔼 q : Auto F × Auto F, (((allowed S E h q).card:ℝ)-E.card*density S^2)^2) ≤
      E.card*density S^2 := by
  classical
  let r := density S^2
  let Y (q : Auto F × Auto F) (x : F) := point S h x q - r
  have product (x y : F) :
      (𝔼 q, Y q x*Y q y) = (𝔼 q,point S h x q*point S h y q)-r^2 := by
    simp only [Y,sub_mul,mul_sub,expect_sub_distrib,←mul_expect,←expect_mul,Fintype.expect_const,pointmean]
    dsimp [r]
    ring
  have second (x : F) : (𝔼 q,point S h x q*point S h x q)=r := by
    rw [show r=(𝔼 q,point S h x q) from (pointmean S h x).symm]
    apply expect_congr rfl
    intro q _
    simp only [point,bit_eq]
    split_ifs <;> norm_num
  have pair (x y : F) : (𝔼 q,Y q x*Y q y) ≤ if x=y then r else 0 := by
    rw [product]
    by_cases he : x=y
    · subst y
      simpa only [ite_true,second] using (sub_le_self r (sq_nonneg r))
    · simp only [if_neg he,sub_nonpos]
      exact pointpair S h he
  have sumY (q : Auto F × Auto F) : ∑ x∈E,Y q x=((allowed S E h q).card:ℝ)-E.card*r := by
    simp [Y,sum_sub_distrib,sum_points]
  calc
    _ = 𝔼 q : Auto F × Auto F, ∑ x∈E, ∑ y∈E,Y q x*Y q y := by
      apply expect_congr rfl
      intro q _
      change (((allowed S E h q).card:ℝ)-E.card*r)^2=_
      rw [←sumY,pow_two,sum_mul]
      simp only [mul_sum]
    _ = ∑ x∈E, ∑ y∈E, 𝔼 q,Y q x*Y q y := by simp_rw [expect_sum_comm]
    _ ≤ ∑ x∈E, ∑ y∈E, if x=y then r else 0 := sum_le_sum (fun x _ => sum_le_sum (fun y _ => pair x y))
    _ = _ := by simp [r]

end Erdos142ColorOverlap

namespace Erdos142ColorOverlap
open Finset
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]

/-- Chebyshev's inequality for a relative threshold below the true mean. -/
theorem weak (S E : Finset F) (h : F) {L : ℝ} (hp : 0 < L)
    (bound : L ≤ E.card*density S^2) :
    (𝔼 q : Auto F × Auto F, if ((allowed S E h q).card:ℝ)< L/2 then (1:ℝ) else 0) ≤ 4/L := by
  let μ := (E.card:ℝ)*density S^2
  have pos : 0<μ := hp.trans_le bound
  let B (q : Auto F × Auto F) : ℝ := if ((allowed S E h q).card:ℝ)< L/2 then 1 else 0
  have each (q : Auto F × Auto F) : B q*(μ/2)^2 ≤ (((allowed S E h q).card:ℝ)-μ)^2 := by
    by_cases low : ((allowed S E h q).card:ℝ)< L/2
    · rw [show B q=1 from if_pos low,one_mul]
      have hi : μ/2 ≤ μ-((allowed S E h q).card:ℝ) := by change L≤μ at bound; linarith
      nlinarith only [pow_le_pow_left₀ (show 0≤μ/2 by positivity) hi 2]
    · simpa only [B,if_neg low,zero_mul] using sq_nonneg (((allowed S E h q).card:ℝ)-μ)
  have second : (𝔼 q, B q)*(μ/2)^2 ≤ μ := by
    rw [Finset.expect_mul]
    exact (expect_le_expect (fun q _ => each q)).trans (variance S E h)
  calc
    _ ≤ 4/μ := by
      change (𝔼 q, B q)≤4/μ
      apply (le_div_iff₀ pos).mpr
      apply (mul_le_mul_iff_left₀ pos).mp
      nlinarith only [second]
    _ ≤ _ := by gcongr

/-- The four affine maps are fixed once. Each nonzero offset has many working
starts from its first or its second prescribed class of admissible sites. -/
theorem all_offsets (S : Finset F) (E₀ E₁ : F→Finset F) {L : ℝ} (pos : 0< L)
    (lo₀ : ∀ h : F, h≠0 → L≤(E₀ h).card*density S^2)
    (lo₁ : ∀ h : F, h≠0 → L≤(E₁ h).card*density S^2)
    (budget : ((Fintype.card F:ℝ)-1)*(4/L)^2<1) :
    ∃ u : Fin 4 → Auto F, ∀ h : F, h≠0 →
      L/2≤((allowed S (E₀ h) h (u 0,u 1)).card:ℝ) ∨
      L/2≤((allowed S (E₁ h) h (u 2,u 3)).card:ℝ) := by
  classical
  let H := (univ : Finset F).erase 0
  let Q := Auto F × Auto F
  let B (E : F→Finset F) (h : F) (q : Q) : ℝ :=
    if ((allowed S (E h) h q).card:ℝ)< L/2 then 1 else 0
  let W (q : Q×Q) (h : F) := B E₀ h q.1 * B E₁ h q.2
  have nn (E : F→Finset F) (h : F) (q : Q) : 0≤ B E h q := by dsimp only [B]; split <;> norm_num
  have single (h : F) (hh : h∈H) : (𝔼 q : Q×Q,W q h) ≤ (4/L)^2 := by
    have nz : h≠0 := (mem_erase.mp hh).1
    rw [show (𝔼 q : Q×Q,W q h)=(𝔼 q : Q,B E₀ h q)*(𝔼 q : Q,B E₁ h q) from pair_expect (B E₀ h) (B E₁ h),pow_two]
    exact mul_le_mul (weak S _ h pos (lo₀ h nz)) (weak S _ h pos (lo₁ h nz))
      (expect_nonneg (fun q _ => nn E₁ h q)) (by positivity)
  have part : (H.card:ℝ) = Fintype.card F-1 := by
    have hp : 1≤ Fintype.card F := Fintype.card_pos
    simp [H,Nat.cast_sub hp]
  have total : (𝔼 q : Q×Q, ∑ h∈H,W q h)<1 := by
    rw [expect_sum_comm]
    exact (sum_le_sum (fun h hh => single h hh)).trans_lt (by simpa only [sum_const,nsmul_eq_mul,part] using budget)
  obtain ⟨q,_,low⟩ := exists_lt_of_expect_lt univ_nonempty total
  refine ⟨![q.1.1,q.1.2,q.2.1,q.2.2],fun h nz => ?_⟩
  change L/2≤((allowed S (E₀ h) h q.1).card:ℝ) ∨ L/2≤((allowed S (E₁ h) h q.2).card:ℝ)
  by_contra! hh
  have point := (single_le_sum (fun h _ => mul_nonneg (nn E₀ h q.1) (nn E₁ h q.2))
    (mem_erase.mpr ⟨nz,mem_univ h⟩ : h∈H)).trans_lt low
  simp only [B,if_pos hh.1,if_pos hh.2,one_mul,lt_self_iff_false] at point

end Erdos142ColorOverlap

namespace Erdos142QuadraticAnchor
open Finset Erdos142QuadraticColor Erdos142ColorOverlap Erdos142AffineSampling Erdos142FiberCRT
open scoped Classical

noncomputable def sites {p : ℕ} [NeZero p] (A B C h : ZMod p) (j l : Fin 4) : Finset (ZMod p) :=
  univ.filter fun x => near (quadratic A B C x) j ∧ near (quadratic A B C (x+h)) l

/-- Inject the accepted starts of a designated color pair into the complete set
of starts in the colored sample. -/
theorem included {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) (A B C h : ZMod p)
    (u : Fin 4 → Auto (ZMod p)) (j l : Fin 4) :
    let V := sample A B C (fun _ => S) (fun c => (u c).val.1) (fun c => (u c).val.2)
    allowed S (sites A B C h j l) h (u j,u l) ⊆ starts V V h := by
  classical
  intro V x hx
  obtain ⟨colors,hxS,hyS⟩ := (allowed_mem ..).mp hx
  obtain ⟨hxj,hyl⟩ := (mem_filter.mp colors).2
  apply (starts_mem ..).mpr
  constructor
  · exact mem_filter.mpr ⟨mem_univ _,j,hxj,slope _,hxS⟩
  · exact mem_filter.mpr ⟨mem_univ _,l,hyl,slope _,hyS⟩

/-- A deterministic lower bound on the number of admissible starts per color
pair is the only input from equidistribution. All other steps are finite. -/
theorem anchor {p k : ℕ} [Fact p.Prime] (hk : 5≤ k)
    (A B C : ZMod p) (S : Finset (ZMod p)) (hf : free k S) {L : ℝ} (pos : 0< L)
    (lo₀ : ∀ h : ZMod p, h≠0 → L≤(sites A B C h 0 1).card*density S^2)
    (lo₁ : ∀ h : ZMod p, h≠0 → L≤(sites A B C h 2 3).card*density S^2)
    (budget : ((p:ℝ)-1)*(4/L)^2<1) :
    ∃ V : Finset (ZMod p), free k V ∧ ∀h, L/2 ≤ ((starts V V h).card:ℝ) := by
  classical
  obtain ⟨u,all⟩ := all_offsets S (fun h => sites A B C h 0 1) (fun h => sites A B C h 2 3)
    pos lo₀ lo₁ (by simpa only [ZMod.card] using budget)
  let V := sample A B C (fun _ => S) (fun c => (u c).val.1) (fun c => (u c).val.2)
  have nonzero (h : ZMod p) (hh : h≠0) : L/2 ≤ ((starts V V h).card:ℝ) := by
    rcases all h hh with lhs|rhs
    · exact lhs.trans (Nat.cast_le.mpr (card_le_card (included S A B C h u 0 1)))
    · exact rhs.trans (Nat.cast_le.mpr (card_le_card (included S A B C h u 2 3)))
  refine ⟨V,sample_free hk A B C _ _ _ (fun _ => hf),fun h => ?_⟩
  by_cases h0 : h=0
  · subst h
    have z : starts V V 0=V := by ext x; simp [starts]
    rw [z]
    exact (nonzero 1 one_ne_zero).trans (Nat.cast_le.mpr (starts_card_le V V 1))
  · exact nonzero h h0

end Erdos142QuadraticAnchor

/- Integer support and numerical density of triangular windows at the four circle centers. -/
namespace Erdos142TriangleColor
open Finset Erdos142QuadraticColor Erdos142QuadraticAnchor
open scoped BigOperators Classical

def interval {p : ℕ} (w : ℕ) : Finset (ZMod p) := (range w).image (fun n : ℕ => (n:ZMod p))

def centerNumerator (p : ℕ) (j : Fin 4) : ℤ := ((p:ℤ)*center j)/25

def windowCenter {p : ℕ} (j : Fin 4) : ZMod p := (centerNumerator p j : ℤ)

noncomputable def triangle {p : ℕ} (B : Finset (ZMod p)) (c z : ZMod p) : ℝ :=
  ((B.filter fun u => u+(z-c)∈B).card:ℝ)/B.card

theorem interval_card {p w : ℕ} (hw : w≤p) : (interval (p:=p) w).card=w := by
  classical
  have injective : Set.InjOn (fun n : ℕ => (n:ZMod p)) (range w) := by
    intro x hx y hy eq
    have bx := mem_range.mp hx
    have by' := mem_range.mp hy
    have v := (ZMod.natCast_eq_natCast_iff' x y p).mp eq
    simpa only [Nat.mod_eq_of_lt (by omega : x<p),Nat.mod_eq_of_lt (by omega : y<p)] using v
  simp only [interval,card_image_of_injOn injective,card_range]

theorem triangle_nonneg {p : ℕ} (B : Finset (ZMod p)) (c z : ZMod p) : 0≤triangle B c z := by
  dsimp [triangle]; positivity

theorem triangle_le_one {p : ℕ} (B : Finset (ZMod p)) (c z : ZMod p) : triangle B c z≤1 := by
  by_cases empty : B=∅
  · simp [empty,triangle]
  · have pos : 0<(B.card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
    exact (div_le_one pos).mpr (Nat.cast_le.mpr (card_filter_le ..))

/-- A hit in the triangle has an integer lift with offset u-v from the center
floor. Since |u-v|≤w-1, widths as large as floor(p/400) fit the open arc. -/
theorem support {p w : ℕ} (hw : 400*w≤p) (j : Fin 4) (z : ZMod p)
    (hit : 0<triangle (interval w) (windowCenter j) z) : near z j := by
  classical
  let B := interval (p:=p) w
  let D := B.filter fun u => u+(z-windowCenter j)∈B
  have nonempty : D.Nonempty := by
    rw [←card_pos]
    by_contra! hh
    have empty : D.card=0 := by omega
    change 0<(D.card:ℝ)/B.card at hit
    simp [empty] at hit
  obtain ⟨u,hu⟩ := nonempty
  obtain ⟨hu₀,hu₁⟩ := mem_filter.mp hu
  obtain ⟨x,hx,ex⟩ := mem_image.mp hu₀
  obtain ⟨y,hy,ey⟩ := mem_image.mp hu₁
  have lx := mem_range.mp hx
  have ly := mem_range.mp hy
  let c := centerNumerator p j
  refine ⟨c+y-x,?_,?_⟩
  · push_cast
    change windowCenter j+(y:ZMod p)-(x:ZMod p)=z
    rw [ex,ey]
    ring
  · have hp : (400:ℤ)*w ≤ p := by exact_mod_cast hw
    have rx : (x:ℤ)<w := by exact_mod_cast lx
    have ry : (y:ℤ)<w := by exact_mod_cast ly
    have rr : 0≤((p:ℤ)*center j)%25 := Int.emod_nonneg _ (by decide)
    have rs : ((p:ℤ)*center j)%25 <25 := Int.emod_lt_of_pos _ (by decide)
    have floor : ((p:ℤ)*center j)%25+25*c = (p:ℤ)*center j := Int.emod_add_mul_ediv _ _
    have eq : 400*(c+y-x)-16*(p:ℤ)*center j=400*((y:ℤ)-x)-16*(((p:ℤ)*center j)%25) := by
      linear_combination 16*floor
    rw [eq,abs_lt]
    constructor <;> omega

/-- The product of two triangular weights is bounded by the indicator of the two
specified color arcs and therefore by their unweighted count after summation. -/
theorem weight_sum_le {p w : ℕ} [NeZero p] (hw : 400*w≤p) (A B C h : ZMod p) (i j : Fin 4) :
    let K := interval (p:=p) w
    (∑ x : ZMod p, triangle K (windowCenter i) (quadratic A B C x) *
      triangle K (windowCenter j) (quadratic A B C (x+h))) ≤ ((sites A B C h i j).card:ℝ) := by
  classical
  intro K
  rw [sites,←sum_boole]
  apply sum_le_sum
  intro x _
  let x₀ := quadratic A B C x
  let x₁ := quadratic A B C (x+h)
  let w₀ := triangle K (windowCenter i) x₀
  let w₁ := triangle K (windowCenter j) x₁
  change w₀*w₁ ≤ if near x₀ i ∧ near x₁ j then 1 else 0
  have n₀ : 0≤w₀ := triangle_nonneg K (windowCenter i) x₀
  have n₁ : 0≤w₁ := triangle_nonneg K (windowCenter j) x₁
  split_ifs with both
  · simpa only [one_mul] using mul_le_mul (triangle_le_one K (windowCenter i) x₀)
      (triangle_le_one K (windowCenter j) x₁) n₁ (zero_le_one' ℝ)
  · by_contra! yes
    exact both ⟨support hw i x₀ (pos_of_mul_pos_left yes n₁),support hw j x₁ (pos_of_mul_pos_right yes n₀)⟩

/-- For p at least 500000², interval width floor(p/400) yields a site
density at least one part in 500000 after subtracting the square-root error. -/
theorem explicit_density {p : ℕ} (big : 500000^2≤p) :
    (p:ℝ)/500000 ≤ (((p/400:ℕ):ℝ)/(p:ℝ))^2*p-Real.sqrt p := by
  have pp : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have wd : p≤500*(p/400) := by omega
  have den : (1:ℝ)/500 ≤ ((p/400:ℕ):ℝ)/(p:ℝ) := by
    apply (div_le_div_iff₀ (by norm_num) pp).mpr
    have hd : (p:ℝ)≤500*((p/400:ℕ):ℝ) := by exact_mod_cast wd
    linarith
  have high : (500000:ℝ)^2≤p := by exact_mod_cast big
  have q := Real.sq_sqrt pp.le
  have nn := Real.sqrt_nonneg (p:ℝ)
  have large : 500000≤Real.sqrt (p:ℝ) := by nlinarith
  have sub := mul_le_mul_of_nonneg_right large nn
  have main := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/500) den 2) pp.le
  nlinarith only [main,sub,q]

end Erdos142TriangleColor

namespace Erdos142QuadraticAnchor
open Finset Erdos142FiberCRT Erdos142ColorOverlap

/-- If both prescribed phase rectangles occupy at least a γ-fraction of
the field at every nonzero offset, the output has at least γ|S|²/(2p)
representations of every difference. -/
theorem from_site_density {p k : ℕ} [Fact p.Prime] (hk : 5≤k)
    (A B C : ZMod p) (S : Finset (ZMod p)) (hf : free k S) (hs : 0<S.card)
    {γ : ℝ} (hg : 0<γ)
    (lo₀ : ∀ h : ZMod p, h≠0 → γ*p≤((sites A B C h 0 1).card:ℝ))
    (lo₁ : ∀ h : ZMod p, h≠0 → γ*p≤((sites A B C h 2 3).card:ℝ))
    (budget : 16*(p:ℝ)^2*((p:ℝ)-1)<γ^2*(S.card:ℝ)^4) :
    ∃ V : Finset (ZMod p), free k V ∧ ∀h, γ*S.card^2/(2*p) ≤ ((starts V V h).card:ℝ) := by
  have pp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have sp : 0<(S.card:ℝ) := by exact_mod_cast hs
  let L := γ*(S.card:ℝ)^2/p
  have pos : 0<L := by dsimp [L]; positivity
  have lower (t : ℕ) (ht : γ*p≤(t:ℝ)) : L≤(t:ℝ)*density S^2 := by
    rw [density,ZMod.card]
    apply le_trans _ (mul_le_mul_of_nonneg_right ht (sq_nonneg _))
    dsimp [L]
    apply le_of_eq
    field_simp
  have bud : ((p:ℝ)-1)*(4/L)^2<1 := by
    dsimp [L]
    field_simp
    nlinarith only [budget]
  obtain ⟨V,hV,all⟩ := anchor hk A B C S hf pos (fun h hh => lower _ (lo₀ h hh))
    (fun h hh => lower _ (lo₁ h hh)) bud
  exact ⟨V,hV,fun h => (le_of_eq (by dsimp [L]; ring) : γ*S.card^2/(2*p) ≤ L/2).trans (all h)⟩

end Erdos142QuadraticAnchor

namespace Erdos142QuadraticCertificate
open Finset Erdos142QuadraticColor Erdos142TriangleColor Erdos142QuadraticAnchor Erdos142FiberCRT
open scoped BigOperators Classical

theorem weight_eq {p : ℕ} [Fact p.Prime] (B : Finset (ZMod p)) (c z : ZMod p) :
    Erdos142QuadraticFourier.weight B c z = triangle B c z := rfl

/-- The Fourier input is used only through the unnormalized two-window lower bound.
The numerical scale and the passage to color classes are exact. -/
theorem site_count {p : ℕ} [Fact p.Prime] (big : 500000^2≤p)
    (fourier : let B := interval (p:=p) (p/400)
      ∀ h : ZMod p, h≠0 → ∀ c d : ZMod p,
        (B.card:ℝ)^2/p-Real.sqrt p ≤ ∑ x : ZMod p,
          Erdos142QuadraticFourier.weight B c (x^2) * Erdos142QuadraticFourier.weight B d ((x+h)^2)) :
    ∀ h : ZMod p, h≠0 → ∀ i j : Fin 4,
      (p:ℝ)/500000 ≤ ((sites 1 0 0 h i j).card:ℝ) := by
  intro h hn i j
  let w := p/400
  let B := interval (p:=p) w
  have hw : 400*w≤p := by dsimp [w]; omega
  have sz : B.card=w := interval_card (Nat.div_le_self _ _)
  have pp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have main := fourier h hn (windowCenter i) (windowCenter j)
  change (B.card:ℝ)^2/p-Real.sqrt p≤_ at main
  rw [sz] at main
  have ar : (p:ℝ)/500000 ≤ (w:ℝ)^2/p-Real.sqrt p := by
    have eq : ((w:ℝ)/p)^2*p=(w:ℝ)^2/p := by field_simp
    simpa only [←eq,w] using explicit_density big
  apply (ar.trans main).trans
  simpa only [weight_eq,quadratic,one_mul,zero_mul,add_zero] using
    weight_sum_le hw (1:ZMod p) 0 0 h i j

/-- The final finite inequality gives |S|²/(1000000p) starts at every field difference. -/
theorem cyclic_from_fourier {p k : ℕ} [Fact p.Prime] (big : 500000^2≤p) (hk : 5≤k)
    (S : Finset (ZMod p)) (hf : free k S) (hs : 0<S.card)
    (budget : 4000000000000*(p:ℝ)^2*((p:ℝ)-1) < (S.card:ℝ)^4)
    (fourier : let B := interval (p:=p) (p/400)
      ∀ h : ZMod p, h≠0 → ∀ c d : ZMod p,
        (B.card:ℝ)^2/p-Real.sqrt p ≤ ∑ x : ZMod p,
          Erdos142QuadraticFourier.weight B c (x^2) * Erdos142QuadraticFourier.weight B d ((x+h)^2)) :
    ∃ V : Finset (ZMod p), free k V ∧ ∀h, (S.card:ℝ)^2/(1000000*p) ≤ ((starts V V h).card:ℝ) := by
  have lower := site_count big fourier
  have low (h : ZMod p) (hn : h≠0) (i j : Fin 4) :
      (1/500000:ℝ)*p ≤ ((sites 1 0 0 h i j).card:ℝ) := by
    calc
      _ = (p:ℝ)/500000 := by ring
      _ ≤ _ := lower h hn i j
  obtain ⟨V,hV,all⟩ := from_site_density hk (1:ZMod p) 0 0 S hf hs (γ:=1/500000)
    (by norm_num) (fun h hn => low h hn 0 1) (fun h hn => low h hn 2 3) (by
      norm_num
      linarith only [budget])
  refine ⟨V,hV,fun h => ?_⟩
  calc
    _ = (1/500000:ℝ)*S.card^2/(2*p) := by ring
    _ ≤ _ := all h

end Erdos142QuadraticCertificate

/- Unconditional finite quadratic-color construction at every large prime. -/
namespace Erdos142QuadraticCertificate
open Finset Erdos142FiberCRT Erdos142TriangleColor Erdos142QuadraticFourier

/-- The explicit finite all-shift theorem for a prime field. -/
theorem cyclic {p k : ℕ} [Fact p.Prime] (big : 500000^2≤p) (hk : 5≤k)
    (S : Finset (ZMod p)) (hf : free k S) (hs : 0<S.card)
    (budget : 4000000000000*(p:ℝ)^2*((p:ℝ)-1)<(S.card:ℝ)^4) :
    ∃ V : Finset (ZMod p), free k V ∧ ∀ h,
      (S.card:ℝ)^2/(1000000*p)≤((starts V V h).card:ℝ) := by
  apply cyclic_from_fourier big hk S hf hs budget
  let B := interval (p:=p) (p/400)
  have hB : B.Nonempty := by
    apply Finset.card_pos.mp
    change 0<(interval (p:=p) (p/400)).card
    rw [interval_card (Nat.div_le_self _ _)]
    omega
  have h₂ : (2:ZMod p)≠0 := by
    change ((2:ℕ):ZMod p)≠0
    intro h
    have := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff _ _).mp h)
    omega
  exact fun h hh c d => site_lower B hB c d h hh h₂
end Erdos142QuadraticCertificate

/- Lifting k-term progressions and pair counts between integer and cyclic intervals. -/
namespace Erdos142QuadraticInterval
open Finset Erdos142FiberCRT Erdos142 Erdos142IntervalExtremal

/-- Every progression in an arc shorter than a semicircle has an ordinary lift
in one of its two orientations. This statement includes composite moduli. -/
theorem short_cyclic {p k L : ℕ} [NeZero p] (hk : 1<k) (small : 2*L<p)
    (A : Finset ℕ) (sub : A⊆Icc 1 L) (hA : (A:Set ℕ).IsAPOfLengthFree k) :
    let S := A.image (fun n : ℕ => (n:ZMod p))
    S.card=A.card ∧ free k S := by
  classical
  intro S
  have lifts {z : ZMod p} (hz : z∈S) : z.val∈A := by
    obtain ⟨x,hx,eq⟩ := mem_image.mp hz
    have xl := (mem_Icc.mp (sub hx)).2
    rw [←eq,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    exact hx
  have forward {a d : ZMod p} (sm : 2*d.val≤p) (hd : d≠0)
      (hall : ∀ i:ℕ, i<k → a+(i:ZMod p)*d∈S) : False := by
    let x (i : ℕ) := (a+(i:ZMod p)*d).val
    have nextVal (i : ℕ) (hi : i+1<k) : x (i+1)=x i+d.val := by
      have upper := (mem_Icc.mp (sub (lifts (hall i (by omega))))).2
      have eq : a+((i+1:ℕ):ZMod p)*d=(a+(i:ZMod p)*d)+d := by push_cast; ring
      exact (congrArg ZMod.val eq).trans (ZMod.val_add_of_lt (by omega))
    have formula (i : ℕ) (hi : i<k) : x i=x 0+i*d.val := by
      induction i with
      | zero => simp
      | succ i ih => rw [nextVal i hi,ih (by omega),Nat.succ_mul,Nat.add_assoc]
    apply (apFree_iff hk).mp hA
    refine ⟨x 0,d.val,ZMod.val_pos.mpr hd,fun i hi => ?_⟩
    change x 0+i*d.val∈A
    rw [←formula i hi]
    exact lifts (hall i hi)
  refine ⟨card_image_of_injOn (fun x hx y hy eq => ?_),?_⟩
  · have xx := (mem_Icc.mp (sub hx)).2
    have yy := (mem_Icc.mp (sub hy)).2
    have e := (ZMod.natCast_eq_natCast_iff' x y p).mp eq
    simpa only [Nat.mod_eq_of_lt (by omega : x<p),Nat.mod_eq_of_lt (by omega : y<p)] using e
  · intro a d hall
    by_contra hd
    by_cases sm : 2*d.val≤p
    · exact forward sm hd hall
    · let _ : NeZero d := ⟨hd⟩
      have neg : 2*(-d).val≤p := by rw [ZMod.val_neg_of_ne_zero]; omega
      apply forward (a:=a+((k-1:ℕ):ZMod p)*d) neg (neg_ne_zero.mpr hd)
      intro i hi
      have hk' : i≤k-1 := by omega
      have eq : a+((k-1:ℕ):ZMod p)*d+(i:ZMod p)*(-d)=a+((k-1-i:ℕ):ZMod p)*d := by
        rw [Nat.cast_sub hk']; ring
      rw [eq]
      exact hall _ (by omega)

/-- A segment of length at most (k−1)p remains free, and every shift leaving
one full period of possible starts retains all its cyclic representations. -/
theorem periodic_segment {n p k t : ℕ} [NeZero p] (hk : 1<k) (ht : t<k) (cap : n≤t*p)
    (V : Finset (ZMod p)) (hf : free k V) :
    ∃ A : Finset ℕ, A⊆Icc 1 n ∧ (A:Set ℕ).IsAPOfLengthFree k ∧
      ∀ h : ℕ, h+p≤n → (starts V V (h:ZMod p)).card≤(starts A A h).card := by
  classical
  let A := (Icc 1 n).filter fun x : ℕ => (x:ZMod p)-1∈V
  refine ⟨A,filter_subset _ _,?_,?_⟩
  · apply (apFree_iff (by omega : 1<k)).mpr
    rintro ⟨a,d,hd,hall⟩
    have div : p∣d := (ZMod.natCast_eq_zero_iff _ _).mp (hf ((a:ZMod p)-1) (d:ZMod p) (by
      intro i hi
      have term := (mem_filter.mp (hall i hi)).2
      convert term using 1; push_cast; ring))
    have large := Nat.le_of_dvd hd div
    have first := (mem_Icc.mp (mem_filter.mp (hall 0 (by omega))).1).1
    have last := (mem_Icc.mp (mem_filter.mp (hall t ht)).1).2
    change a+t*d≤n at last
    have := Nat.mul_le_mul_left t large
    omega
  · intro h hh
    apply card_le_card_of_injOn (fun z : ZMod p => z.val+1)
    · intro z hz
      obtain ⟨z₀,z₁⟩ := (starts_mem ..).mp hz
      have zlt := z.val_lt
      change z.val+1∈starts A A h
      apply (starts_mem ..).mpr
      refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩⟩
      · simpa using z₀
      · simpa [add_right_comm] using z₁
    · intro z _ y _ eq
      change z.val+1=y.val+1 at eq
      exact ZMod.val_injective p (by omega)

end Erdos142QuadraticInterval

/- Upper bounds on the least popular member of a finite set of integer shifts. -/
namespace Erdos142QuadraticInterval
open Finset Erdos142FiberCRT Erdos142 Erdos142IntervalExtremal

/-- A least popular integer shift costs at most the reciprocal of the tested
band size times the total number of ordered pairs. -/
theorem least_shift (A : Finset ℕ) (D : Finset ℕ) (hD : D.Nonempty) :
    ∃ h∈D, D.card*(starts A A h).card≤A.card^2 := by
  classical
  obtain ⟨h,mem,best⟩ := D.exists_min_image (fun d => (starts A A d).card) hD
  refine ⟨h,mem,?_⟩
  have tot : (D.sigma fun d => starts A A d).card≤(A×ˢA).card := by
    apply card_le_card_of_injOn (fun w : (d:ℕ) × ℕ => (w.2,w.2+w.1))
    · intro w hw
      exact mem_product.mpr ((starts_mem ..).mp (mem_sigma.mp hw).2)
    · intro u hu v hv eq
      obtain ⟨a,x⟩ := u
      obtain ⟨b,y⟩ := v
      change (x,x+a)=(y,y+b) at eq
      obtain ⟨rfl,e⟩ := Prod.mk.inj eq
      have : a=b := by omega
      subst b
      rfl
  calc
    _ = ∑ _d∈D, (starts A A h).card := by simp
    _ ≤ ∑ d∈D, (starts A A d).card := sum_le_sum best
    _ = _ := (card_sigma ..).symm
    _ ≤ _ := tot
    _ = _ := by simp [pow_two]

theorem upper {n k : ℕ} (hn : 4≤n) (A : Finset ℕ) (sub : A⊆Icc 1 n)
    (hf : (A:Set ℕ).IsAPOfLengthFree k) :
    ∃ h : ℕ, 1≤h ∧ h≤n/2 ∧ n*(starts A A h).card≤4*(r k n)^2 := by
  have nonempty : (Icc 1 (n/2)).Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨h,mem,cap⟩ := least_shift A _ nonempty
  have m := mem_Icc.mp mem
  refine ⟨h,m.1,m.2,?_⟩
  have sq := Nat.pow_le_pow_left (card_le_r sub hf) 2
  have hb : n≤4*(Icc 1 (n/2)).card := by simp; omega
  calc
    _ ≤ (4*(Icc 1 (n/2)).card)*(starts A A h).card := Nat.mul_le_mul_right _ hb
    _ = 4*((Icc 1 (n/2)).card*(starts A A h).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 4 (cap.trans sq)

end Erdos142QuadraticInterval

/- Uniform lower bounds for the true extremal interval pair statistic. -/
namespace Erdos142QuadraticInterval
open Finset Erdos142FiberCRT Erdos142 Erdos142IntervalExtremal

theorem r_four_le {k : ℕ} (hk : 4≤k) (n : ℕ) : r 4 n≤r k n := by
  obtain ⟨A,hA,hf,hc⟩ := exists_maximizer (by decide : 1<4) n
  rw [hc]
  apply card_le_r hA
  apply (apFree_iff (by omega : 1<k)).mpr
  rintro ⟨a,d,hd,hall⟩
  exact (apFree_iff (by decide : 1<4)).mp hf ⟨a,d,hd,fun i hi => hall i (by omega)⟩

/-- The probability budget follows uniformly from one fixed Behrend estimate
at the length of the input arc. -/
theorem probability_budget {L p k : ℕ} (hk : 4≤k) (hL : 0<L) (hLp : p≤8*L)
    (pos : 0<(r 4 L:ℝ)) (density : 1≤(L:ℝ)/r 4 L)
    (room : 100000000000000000*((L:ℝ)/r 4 L)^16<L) :
    4000000000000*(p:ℝ)^2*((p:ℝ)-1)<(r k L:ℝ)^4 := by
  have lp : 0<(L:ℝ) := by exact_mod_cast hL
  have d4 := pow_le_pow_right₀ density (by decide : 4≤16)
  have small : 100000000000000000*((L:ℝ)/r 4 L)^4<L :=
    (mul_le_mul_of_nonneg_left d4 (by norm_num)).trans_lt room
  rw [div_pow,mul_div_assoc',div_lt_iff₀ (pow_pos pos 4)] at small
  have large : 100000000000000000*(L:ℝ)^3<(r 4 L:ℝ)^4 := by
    apply (mul_lt_mul_iff_right₀ lp).mp
    nlinarith only [small]
  have cube := pow_le_pow_left₀ (Nat.cast_nonneg p) (by exact_mod_cast hLp : (p:ℝ)≤8*L) 3
  have inc := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast r_four_le hk L :
    (r 4 L:ℝ)≤r k L) 4
  nlinarith only [cube,large,inc,sq_nonneg (p:ℝ),pow_nonneg lp.le 3]

private theorem scale_bounds {M B n p : ℕ} (hn : 16*(M+(B+1))≤n) (lo : n/4<p) :
    B≤p ∧ M≤p/4 := by omega

/-- One set attains a constant times the true extremal second moment at every
integer offset up to one half of the ambient interval. The threshold and
the constant work uniformly for all lengths k≥5. -/
theorem interval : ∃ N₀ : ℕ, ∀ n≥N₀, ∀ k : ℕ, 5≤k →
    ∃ A : Finset ℕ, A⊆Icc 1 n ∧ (A:Set ℕ).IsAPOfLengthFree k ∧
      ∀ h : ℕ, h≤n/2 → (r k n:ℝ)^2/(1024000000*n)≤((starts A A h).card:ℝ) := by
  obtain ⟨M,hM⟩ := Erdos142DensityFloor.eventual_room (100000000000000000:ℝ) (by norm_num)
  refine ⟨16*(M+250000000001),?_⟩
  intro n hn k hk
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (n/4) (by omega)
  let _ : Fact p.Prime := ⟨hp⟩
  let L := p/4
  obtain ⟨big,LM⟩ := scale_bounds (B:=500000^2) hn lo
  clear hn
  obtain ⟨one,pos,density,room⟩ := hM L LM
  obtain ⟨E,hE,hf,sz⟩ := exists_maximizer (by omega : 1<k) L
  let S := E.image (fun x : ℕ => (x:ZMod p))
  obtain ⟨cs,cyc⟩ := short_cyclic (p:=p) (by omega : 1<k) (by dsimp [L]; omega : 2*L<p) E hE hf
  change S.card=E.card at cs
  change free k S at cyc
  have card : S.card=r k L := cs.trans sz.symm
  have monot := r_four_le (by omega : 4≤k) L
  have sc : 0<S.card := by
    rw [card]
    exact (show 0<r 4 L by exact_mod_cast pos).trans_le monot
  have pp : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have budget := probability_budget (p:=p) (by omega : 4≤k) (by omega : 0<L)
    (by dsimp [L]; omega : p≤8*L) pos density room
  rw [←card] at budget
  obtain ⟨V,hV,hcount⟩ := Erdos142QuadraticCertificate.cyclic big hk S cyc sc budget
  obtain ⟨A,As,Af,Ac⟩ := periodic_segment (by omega : 1<k) (by omega : 4<k)
    (by omega : n≤4*p) V hV
  refine ⟨A,As,Af,?_⟩
  intro h hh
  have c := hcount (h:ZMod p)
  have b := Ac h (by omega)
  apply le_trans _ (c.trans (by exact_mod_cast b))
  have bigN := (r_mono (by omega : 1<k) (by dsimp [L]; omega : n≤32*L)).trans
    (r_mul_le (by omega : 1<k) L 32)
  have rs : (r k n:ℝ)≤32*S.card := by rw [card]; exact_mod_cast bigN
  have pN : (p:ℝ)≤n := by exact_mod_cast (show p≤n by omega)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ (32*(S.card:ℝ))^2*(1000000*n) :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) rs 2)
        (mul_le_mul_of_nonneg_left pN (by norm_num)) (by positivity) (by positivity)
    _ = _ := by ring

end Erdos142QuadraticInterval

/- A single near-extremizer with uniform representations, and the matching upper estimate. -/
namespace Erdos142QuadraticInterval
open Finset Erdos142FiberCRT Erdos142

/-- The same witness witnessing every shift must itself be a constant fraction
of a true extremizer, by the upper bound for its least popular shift. -/
theorem sharp : ∃ N₀ : ℕ, ∀ n≥N₀, ∀ k : ℕ, 5≤k →
    (∃ A : Finset ℕ, A⊆Icc 1 n ∧ (A:Set ℕ).IsAPOfLengthFree k ∧ r k n≤64000*A.card ∧
      ∀ h : ℕ, h≤n/2 → (r k n:ℝ)^2/(1024000000*n)≤((starts A A h).card:ℝ)) ∧
    (∀ A : Finset ℕ, A⊆Icc 1 n → (A:Set ℕ).IsAPOfLengthFree k →
      ∃ h : ℕ, 1≤h ∧ h≤n/2 ∧ n*(starts A A h).card≤4*(r k n)^2) := by
  obtain ⟨M,prop⟩ := interval
  refine ⟨max 4 M,?_⟩
  intro n hn k hk
  have hn4 : 4≤n := (le_max_left _ _).trans hn
  obtain ⟨A,sub,hf,low⟩ := prop n ((le_max_right _ _).trans hn) k hk
  refine ⟨⟨A,sub,hf,?_,low⟩,fun E s f => upper hn4 E s f⟩
  let D := Icc 1 (n/2)
  have nemp : D.Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨h,hh,cap⟩ := least_shift A D nemp
  have estimate := low h (mem_Icc.mp hh).2
  have positive : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have ratio := (div_le_iff₀ (by positivity)).mp estimate
  have span : n≤4*D.card := by simp [D]; omega
  have mul := (Nat.mul_le_mul_right (starts A A h).card span).trans
    (show (4*D.card)*(starts A A h).card≤4*A.card^2 by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 4 cap)
  have total : (n:ℝ)*((starts A A h).card:ℝ)≤4*(A.card:ℝ)^2 := by exact_mod_cast mul
  have squares : (r k n:ℝ)^2≤(64000*(A.card:ℝ))^2 := by nlinarith only [ratio,total]
  exact_mod_cast (show (r k n:ℝ)≤64000*(A.card:ℝ) from
    (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide : 2≠0)).mp squares)

end Erdos142QuadraticInterval

/- The upper prefactor one for positive differences and the resulting witness size. -/
namespace Erdos142QuadraticInterval
open Finset Erdos142FiberCRT Erdos142
open Erdos142IntervalExtremal

/-- Strictly positive differences count every unordered pair at most once. -/
theorem least_positive {n : ℕ} (hn : 2≤n) (A : Finset ℕ) :
    ∃ h : ℕ, 1≤h ∧ h≤n/2 ∧ n*(starts A A h).card≤A.card^2 := by
  classical
  let D := Icc 1 (n/2)
  have ne : D.Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨h,hh,best⟩ := D.exists_min_image (fun d => (starts A A d).card) ne
  have tot : (D.sigma fun d => starts A A d).card≤
      ((A×ˢA).filter fun x : ℕ×ℕ => x.1<x.2).card := by
    apply card_le_card_of_injOn (fun w : (d:ℕ) × ℕ => (w.2,w.2+w.1))
    · rintro ⟨d,x⟩ hw
      obtain ⟨hd,hx⟩ := mem_sigma.mp hw
      have pos : 1≤d := (mem_Icc.mp hd).1
      exact mem_filter.mpr ⟨mem_product.mpr ((starts_mem ..).mp hx),by change x<x+d; omega⟩
    · rintro ⟨a,x⟩ _ ⟨b,y⟩ _ eq
      change (x,x+a)=(y,y+b) at eq
      obtain ⟨rfl,e⟩ := Prod.mk.inj eq
      have : a=b := by omega
      subst b
      rfl
  let C := (starts A A h).card
  have small : (n/2)*C≤A.card*(A.card-1)/2 := by
    calc
      _ = ∑ _d∈D, C := by simp [D]
      _ ≤ ∑ d∈D, (starts A A d).card := sum_le_sum best
      _ = _ := (card_sigma ..).symm
      _ ≤ _ := tot
      _ = _ := by rw [card_product_filter_lt,Nat.choose_two_right]
  have cap₂ : (2*(n/2))*C≤A.card*(A.card-1) := by
    calc
      _ = ((n/2)*C)*2 := by ring
      _ ≤ (A.card*(A.card-1)/2)*2 := Nat.mul_le_mul_right _ small
      _ ≤ _ := Nat.div_mul_le_self _ _
  have cap₁ : C≤A.card := starts_card_le .. 
  refine ⟨h,(mem_Icc.mp hh).1,(mem_Icc.mp hh).2,?_⟩
  change n*C≤A.card^2
  calc
    _ ≤ (2*(n/2)+1)*C := Nat.mul_le_mul_right _ (by omega)
    _ = (2*(n/2))*C+C := by ring
    _ ≤ A.card*(A.card-1)+A.card := Nat.add_le_add cap₂ cap₁
    _ = _ := by cases eq : A.card <;> simp [Nat.mul_succ,pow_two]

/-- Both constants work for the same interval ranges and all k≥5. -/
theorem sharp_one : ∃ N₀ : ℕ, ∀ n≥N₀, ∀ k : ℕ, 5≤k →
    (∃ A : Finset ℕ, A⊆Icc 1 n ∧ (A:Set ℕ).IsAPOfLengthFree k ∧ r k n≤32000*A.card ∧
      ∀ h : ℕ, h≤n/2 → (r k n:ℝ)^2/(1024000000*n)≤((starts A A h).card:ℝ)) ∧
    (∀ A : Finset ℕ, A⊆Icc 1 n → (A:Set ℕ).IsAPOfLengthFree k →
      ∃ h : ℕ, 1≤h ∧ h≤n/2 ∧ n*(starts A A h).card≤(r k n)^2) := by
  obtain ⟨M,property⟩ := interval
  refine ⟨max 2 M,?_⟩
  intro n hn k hk
  have hn₂ : 2≤n := (le_max_left _ _).trans hn
  obtain ⟨A,sub,hf,low⟩ := property n ((le_max_right _ _).trans hn) k hk
  constructor
  · obtain ⟨h,_,hh,upper⟩ := least_positive hn₂ A
    refine ⟨A,sub,hf,?_,low⟩
    have pos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have ratio := (div_le_iff₀ (by positivity)).mp (low h hh)
    have hi : (n:ℝ)*((starts A A h).card:ℝ)≤(A.card:ℝ)^2 := by exact_mod_cast upper
    have sqs : (r k n:ℝ)^2≤(32000*(A.card:ℝ))^2 := by nlinarith only [ratio,hi]
    exact_mod_cast ((pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide : 2≠0)).mp sqs)
  · intro A sub hf
    obtain ⟨h,pos,hh,hi⟩ := least_positive hn₂ A
    exact ⟨h,pos,hh,hi.trans (Nat.pow_le_pow_left (card_le_r sub hf) 2)⟩

end Erdos142QuadraticInterval

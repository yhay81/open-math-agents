import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Field.ZMod

/-! Independent affine fibers give a cyclic progression-free anchor with uniform shift counts. -/

namespace Erdos142FiberSampling

open Finset
open scoped BigOperators Classical

variable {I J K Ω : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype Ω] [Nonempty Ω]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- Restricting a uniform assignment to an embedded set of coordinates preserves uniformity. -/
theorem uniform_restrict (e : J ↪ I) (f : (J→Ω) → ℝ) :
    (𝔼 u : I→Ω, f (fun j => u (e j))) = 𝔼 v : J→Ω, f v := by
  let R := Set.range e
  let T := {i : I // i∈R}
  let Z := {i : I // i∉R}
  let η : J ≃ T := Equiv.ofInjective e e.injective
  let π : (I→Ω) ≃ (T→Ω) × (Z→Ω) :=
    Equiv.piEquivPiSubtypeProd (fun i => i∈R) (fun _ => Ω)
  let ψ : (T→Ω) ≃ (J→Ω) := η.symm.arrowCongr (Equiv.refl Ω)
  calc
    _ = 𝔼 uv : (T→Ω) × (Z→Ω), f (ψ uv.1) := Fintype.expect_equiv π _ _ (fun _ => rfl)
    _ = 𝔼 u : T→Ω, f (ψ u) := by
      rw [←univ_product_univ,expect_product]
      simp only [Fintype.expect_const]
    _ = _ := Fintype.expect_equiv ψ _ _ (fun _ => rfl)

omit [Nonempty Ω] in
theorem independent_product (f : J → Ω → ℝ) :
    (𝔼 u : J→Ω, ∏ j, f j (u j)) = ∏ j, 𝔼 v : Ω, f j v := by
  simp only [Fintype.expect_eq_sum_div_card,←Fintype.prod_sum,prod_div_distrib,prod_const,card_univ,
    Fintype.card_fun,Nat.cast_pow]

theorem blocks_product (e : J × K ↪ I) (f : J → (K→Ω) → ℝ) :
    (𝔼 u : I→Ω, ∏ j, f j (fun k => u (e (j,k)))) = ∏ j, 𝔼 v : K→Ω, f j v := by
  calc
    _ = 𝔼 u : J × K → Ω, ∏ j, f j (fun k => u (j,k)) :=
      uniform_restrict e (fun u => ∏ j, f j (fun k => u (j,k)))
    _ = 𝔼 u : J → K → Ω, ∏ j, f j (u j) :=
      Fintype.expect_equiv (Equiv.curry J K Ω) _ _ (fun _ => rfl)
    _ = _ := independent_product f

theorem exp_penalty {x : ℝ} (hx : 0≤x) (h₁ : x≤1) : Real.exp (-x)≤1-x/2 := by
  have he := Real.add_one_le_exp x
  rw [Real.exp_neg]
  calc
    _ ≤ 1/(1+x) := by rw [one_div]; exact inv_anti₀ (by linarith) (by linarith)
    _ ≤ _ := (div_le_iff₀ (by linarith)).mpr (by nlinarith [mul_nonneg hx (sub_nonneg.mpr h₁)])

theorem block_laplace (e : J × K ↪ I) (Y : J → (K→Ω) → ℝ)
    (hY : ∀ j v, Y j v∈Set.Icc (0:ℝ) 1) :
    (𝔼 u : I→Ω, Real.exp (-(∑ j, Y j (fun k => u (e (j,k)))))) ≤
      Real.exp (-(∑ j, 𝔼 v : K→Ω, Y j v)/2) := by
  have each (j : J) : (𝔼 v : K→Ω, Real.exp (-Y j v)) ≤ Real.exp (-(𝔼 v : K→Ω, Y j v)/2) := by
    calc
      _ ≤ (𝔼 v : K→Ω, (1-Y j v/2)) := expect_le_expect (fun v _ => exp_penalty (hY j v).1 (hY j v).2)
      _ = 1-(𝔼 v : K→Ω, Y j v)/2 := by
        rw [expect_sub_distrib,Fintype.expect_const]
        simp only [div_eq_mul_inv]
        exact congrArg (fun z : ℝ => 1-z) (Finset.expect_mul univ (Y j) (2:ℝ)⁻¹).symm
      _ ≤ _ := by linarith [Real.add_one_le_exp (-(𝔼 v : K→Ω, Y j v)/2)]
  calc
    _ = 𝔼 u : I→Ω, ∏ j, Real.exp (-Y j (fun k => u (e (j,k)))) := by
      apply Finset.expect_congr rfl
      intro u _
      rw [←Real.exp_sum,Finset.sum_neg_distrib]
    _ = ∏ j, 𝔼 v : K→Ω, Real.exp (-Y j v) := blocks_product e (fun j v => Real.exp (-Y j v))
    _ ≤ ∏ j, Real.exp (-(𝔼 v : K→Ω, Y j v)/2) :=
      Finset.prod_le_prod
        (fun (j : J) _ => Finset.expect_nonneg (fun (v : K→Ω) _ => (Real.exp_pos (-Y j v)).le))
        (fun j _ => each j)
    _ = _ := by
      simp only [←Real.exp_sum,div_eq_mul_inv,←Finset.sum_mul,Finset.sum_neg_distrib]

/-- A union bound for a family of finite Laplace-transform estimates. -/
theorem laplace_union {D X : Type*} [Fintype D] [Fintype X] [Nonempty X]
    (Z : X→D→ℝ) (m : D→ℝ)
    (hLap : ∀ h, (𝔼 u : X, Real.exp (-Z u h))≤Real.exp (-m h/2))
    (hbudget : ∑ h, Real.exp (-m h/4)<1) :
    ∃ u : X, ∀ h, m h/4 ≤ Z u h := by
  let W (u : X) (h : D) := Real.exp (m h/4-Z u h)
  have hsingle (h : D) : (𝔼 u : X, W u h) ≤ Real.exp (-m h/4) := by
    calc
      _ = Real.exp (m h/4)*(𝔼 u : X, Real.exp (-Z u h)) := by
        simp only [W,sub_eq_add_neg,Real.exp_add,←Finset.mul_expect]
      _ ≤ Real.exp (m h/4)*Real.exp (-m h/2) := mul_le_mul_of_nonneg_left (hLap h) (Real.exp_pos _).le
      _ = _ := by rw [←Real.exp_add]; congr 1; ring
  have hsum : (𝔼 u : X, ∑ h, W u h)<1 := by
    rw [expect_sum_comm]
    exact lt_of_le_of_lt (sum_le_sum (fun h _ => hsingle h)) hbudget
  obtain ⟨u,_,hu⟩ := exists_lt_of_expect_lt univ_nonempty hsum
  refine ⟨u,fun h => ?_⟩
  have pos (k : D) (_ : k∈(univ : Finset D)) : 0≤W u k := (Real.exp_pos _).le
  have hw : W u h≤∑ k,W u k := single_le_sum pos (mem_univ h)
  have hl : Real.exp (m h/4-Z u h)<Real.exp 0 := by simpa only [Real.exp_zero] using hw.trans_lt hu
  exact le_of_lt (by linarith [Real.exp_lt_exp.mp hl] : m h/4<Z u h)

/-- The tests may have different coordinate blocks. Independence is needed only inside one test. -/
theorem simultaneous {D : Type*} [Fintype D] (J K : D → Type*)
    [∀ h, Fintype (J h)] [∀ h, Fintype (K h)]
    (e : ∀ h, J h × K h ↪ I) (Y : ∀ h, J h → (K h→Ω) → ℝ)
    (hY : ∀ h j v, Y h j v∈Set.Icc (0:ℝ) 1) (m : D→ℝ)
    (hmean : ∀ h, m h ≤ ∑ j, 𝔼 v : K h→Ω, Y h j v)
    (hbudget : ∑ h, Real.exp (-m h/4) < 1) :
    ∃ u : I→Ω, ∀ h, m h/4 ≤ ∑ j, Y h j (fun k => u (e h (j,k))) := by
  apply laplace_union _ m _ hbudget
  intro h
  apply (block_laplace (e h) (Y h) (hY h)).trans
  exact Real.exp_le_exp.mpr (by linarith [hmean h])

end Erdos142FiberSampling

namespace Erdos142FiberCRT

open Finset
open scoped Classical

variable {G F : Type*} [CommRing G] [Field F] [Fintype G] [Fintype F]

def free {V : Type*} [CommRing V] (k : ℕ) (T : Finset V) : Prop :=
  ∀ a d : V, (∀ i : ℕ, i<k → a+(i:V)*d∈T) → d=0

noncomputable def fiber (S : Finset F) (ab : F×F) : Finset F :=
  if ab.1=0 then ∅ else univ.filter fun z => ab.1*z+ab.2∈S

noncomputable def assembly (T : Finset G) (A : G→Finset F) : Finset (G×F) :=
  univ.filter fun w => w.1∈T ∧ w.2∈A w.1

noncomputable def starts {V : Type*} [Add V] (A B : Finset V) (h : V) : Finset V :=
  A.filter fun x => x+h∈B

theorem starts_mem {V : Type*} [Add V] (A B : Finset V) (x h : V) :
    x∈starts A B h ↔ x∈A ∧ x+h∈B := by simp [starts]

theorem starts_card_le {V : Type*} [Add V] (A B : Finset V) (h : V) :
    (starts A B h).card≤A.card := card_filter_le _ _

theorem affine_free {k : ℕ} (hk : 0<k) {S : Finset F} (hf : free k S) (ab : F×F) :
    free k (fiber S ab) := by
  intro a d hall
  by_cases h : ab.1=0
  · have h₀ := hall 0 hk
    simp [fiber,h] at h₀
  · have hm : ab.1*d=0 := hf (ab.1*a+ab.2) (ab.1*d) (fun i hi => by
      have he : ab.1*a+ab.2+(i:F)*(ab.1*d)=ab.1*(a+(i:F)*d)+ab.2 := by ring
      rw [he]
      simpa [fiber,h] using hall i hi)
    exact (mul_eq_zero.mp hm).resolve_left h

omit [CommRing G] [Field F] in
theorem assembly_mem (T : Finset G) (A : G→Finset F) (w : G×F) :
    w∈assembly T A ↔ w.1∈T ∧ w.2∈A w.1 := by simp [assembly]

theorem assembly_free {k : ℕ} (hk : 3≤k) {T : Finset G} (hT : free 3 T)
    (A : G→Finset F) (hA : ∀ x, free k (A x)) : free k (assembly T A) := by
  intro a d hall
  have h₁ : d.1=0 := hT a.1 d.1 (fun i hi =>
    ((assembly_mem ..).mp (hall i (by omega))).1)
  have h₂ : d.2=0 := hA a.1 a.2 d.2 (fun i hi => by
    have h := ((assembly_mem ..).mp (hall i hi)).2
    change a.2+(i:F)*d.2∈A (a.1+(i:G)*d.1) at h
    simpa only [h₁,mul_zero,add_zero] using h)
  exact Prod.ext h₁ h₂

theorem assembly_count (T : Finset G) (A : G→Finset F) (e : G) (v : F) :
    (∑ x∈starts T T e, (starts (A x) (A (x+e)) v).card) ≤
      (starts (assembly T A) (assembly T A) (e,v)).card := by
  rw [←card_sigma]
  apply card_le_card_of_injOn (fun z : (x:G) × F => (z.1,z.2))
  · rintro ⟨x,y⟩ hz
    obtain ⟨hb,hf⟩ := mem_sigma.mp hz
    obtain ⟨h₁,h₂⟩ := (starts_mem ..).mp hb
    obtain ⟨h₃,h₄⟩ := (starts_mem ..).mp hf
    exact (starts_mem ..).mpr ⟨(assembly_mem ..).mpr ⟨h₁,h₃⟩,(assembly_mem ..).mpr ⟨h₂,h₄⟩⟩
  · rintro ⟨x,y⟩ _ ⟨z,w⟩ _ eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rfl

noncomputable def pull {m p : ℕ} (hc : m.Coprime p) (U : Finset (ZMod m × ZMod p)) :
    Finset (ZMod (m*p)) := U.image (ZMod.chineseRemainder hc).symm

theorem pull_mem {m p : ℕ} (hc : m.Coprime p) (U : Finset (ZMod m × ZMod p)) (w : ZMod (m*p)) :
    w∈pull hc U ↔ ZMod.chineseRemainder hc w∈U := by
  constructor
  · intro hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    simpa only [RingEquiv.apply_symm_apply] using hz
  · intro hw
    exact mem_image.mpr ⟨_,hw,RingEquiv.symm_apply_apply _ _⟩

theorem pull_free {m p k : ℕ} (hc : m.Coprime p) (U : Finset (ZMod m × ZMod p))
    (hU : free k U) : free k (pull hc U) := by
  intro a d hall
  let φ := ZMod.chineseRemainder hc
  have H : φ d=0 := hU (φ a) (φ d) (fun i hi => by
    have hi' := (pull_mem hc U _).mp (hall i hi)
    simpa only [φ,map_add,map_mul,map_natCast] using hi')
  exact φ.injective (H.trans φ.map_zero.symm)

theorem pull_count {m p : ℕ} (hc : m.Coprime p) (U : Finset (ZMod m × ZMod p)) (h : ZMod (m*p)) :
    (starts U U (ZMod.chineseRemainder hc h)).card ≤
      (starts (pull hc U) (pull hc U) h).card := by
  let φ := ZMod.chineseRemainder hc
  apply card_le_card_of_injOn φ.symm
  · intro x hx
    obtain ⟨h₁,h₂⟩ := (starts_mem ..).mp hx
    refine (starts_mem ..).mpr ⟨(pull_mem hc U _).mpr ?_,(pull_mem hc U _).mpr ?_⟩
    · exact (φ.apply_symm_apply x).symm ▸ h₁
    · simpa only [map_add,φ,RingEquiv.apply_symm_apply] using h₂
  · exact φ.symm.injective.injOn

end Erdos142FiberCRT

namespace Erdos142FiberPopulation

open Finset Erdos142FiberCRT Erdos142FiberSampling
open scoped BigOperators Classical

variable {G F Ω : Type*} [CommRing G] [Field F] [Fintype G] [Fintype F] [Fintype Ω] [Nonempty Ω]
variable [DecidableEq G]

def oneCoord (T : Finset G) : ↥T × Unit ↪ G where
  toFun z := z.1.val
  inj' := by rintro ⟨x,⟨⟩⟩ ⟨y,⟨⟩⟩ he; exact Prod.ext (Subtype.ext he) rfl

omit [Fintype G] [DecidableEq G] in
theorem no_adjacent {T : Finset G} (hT : free 3 T) {x h : G} (hne : h≠0)
    (hx : x∈T) (hy : x+h∈T) (hz : x+h+h∈T) : False := by
  apply hne
  apply hT x h
  intro i hi
  interval_cases i <;> simp_all [two_mul,add_assoc]

noncomputable def twoCoord (T : Finset G) {h : G} (hT : free 3 T) (hne : h≠0) :
    ↥(starts T T h) × Bool ↪ G where
  toFun z := if z.2 then z.1.val+h else z.1.val
  inj' := by
    rintro ⟨⟨x,hx⟩,b⟩ ⟨⟨y,hy⟩,c⟩ eq
    obtain ⟨hx₁,hx₂⟩ := (starts_mem ..).mp hx
    obtain ⟨hy₁,hy₂⟩ := (starts_mem ..).mp hy
    cases b <;> cases c
    · exact Prod.ext (Subtype.ext eq) rfl
    · change x=y+h at eq
      exact (no_adjacent hT hne hy₁ hy₂ (eq ▸ hx₂)).elim
    · change x+h=y at eq
      exact (no_adjacent hT hne hx₁ hx₂ (eq.symm ▸ hy₂)).elim
    · exact Prod.ext (Subtype.ext (add_right_cancel eq)) rfl

/-- Finite inputs consist of capped single-fiber and cross-fiber statistics and their means.
The same assignment serves every shift of the product, including the zero shift. -/
theorem simultaneous_fibers (T : Finset G) (hT : free 3 T) (A : Ω→Finset F)
    (s m : ℝ) (hs : 0<s)
    (hcard : ∀ a, ((A a).card : ℝ)≤s)
    (same : ∀ v : F, m ≤ (T.card:ℝ) *
      (𝔼 a : Ω, ((starts (A a) (A a) v).card:ℝ)/s))
    (cross : ∀ e : G, e≠0 → ∀ v : F, m ≤ ((starts T T e).card:ℝ) *
      (𝔼 a : Ω×Ω, ((starts (A a.1) (A a.2) v).card:ℝ)/s))
    (budget : (Fintype.card (G×F):ℝ)*Real.exp (-m/4)<1) :
    ∃ u : G→Ω, ∀ e : G, ∀ v : F,
      m*s/4 ≤ ((starts (assembly T (A ∘ u)) (assembly T (A ∘ u)) (e,v)).card:ℝ) := by
  let Y (p q : Ω) (v : F) := ((starts (A p) (A q) v).card:ℝ)/s
  have hY (a b : Ω) (v : F) : Y a b v∈Set.Icc (0:ℝ) 1 := by
    have hle : (starts (A a) (A b) v).card ≤ (A a).card := starts_card_le _ _ _
    exact ⟨div_nonneg (by positivity) hs.le,(div_le_one hs).mpr ((Nat.cast_le.mpr hle).trans (hcard a))⟩
  let Z (u : G→Ω) (d : G×F) := ∑ x∈starts T T d.1,Y (u x) (u (x+d.1)) d.2
  have hLap (d : G×F) : (𝔼 u : G→Ω, Real.exp (-Z u d)) ≤ Real.exp (-m/2) := by
    rcases d with ⟨e,v⟩
    by_cases he : e=0
    · subst e
      let f (_i : ↥T) (a : Unit→Ω) := Y (a ()) (a ()) v
      have E (i : ↥T) : (𝔼 a : Unit→Ω, f i a)=(𝔼 a : Ω,Y a a v) :=
        Fintype.expect_equiv (Equiv.funUnique Unit Ω) _ _ (fun _ => rfl)
      have hzero : starts T T 0=T := by ext x; simp [starts]
      have Hz (u : G→Ω) : Z u (0,v)=∑ j : ↥T, f j (fun k => u (oneCoord T (j,k))) := by
        change (∑ x∈starts T T 0,Y (u x) (u (x+0)) v)=∑ j : ↥T,Y (u j.val) (u j.val) v
        rw [hzero]
        simpa only [add_zero] using (T.sum_coe_sort (fun x => Y (u x) (u x) v)).symm
      have hmean : m≤∑ j : ↥T, 𝔼 a : Unit→Ω, f j a := by
        simpa only [E,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] using (same v)
      simp only [Hz]
      apply (block_laplace (oneCoord T) f (fun j a => hY (a ()) (a ()) v)).trans
      exact Real.exp_le_exp.mpr (by linarith)
    · let R := starts T T e
      let f (_i : ↥R) (a : Bool→Ω) := Y (a false) (a true) v
      have E (i : ↥R) : (𝔼 a : Bool→Ω, f i a)=(𝔼 a : Ω×Ω,Y a.1 a.2 v) :=
        Fintype.expect_equiv (Equiv.boolArrowEquivProd Ω) _ _ (fun _ => rfl)
      have Hz (u : G→Ω) : Z u (e,v)=∑ j : ↥R, f j (fun k => u (twoCoord T hT he (j,k))) := by
        change (∑ x∈R,Y (u x) (u (x+e)) v)=∑ j : ↥R,Y (u j.val) (u (j.val+e)) v
        exact (R.sum_coe_sort (fun x => Y (u x) (u (x+e)) v)).symm
      have hmean : m≤∑ j : ↥R, 𝔼 a : Bool→Ω, f j a := by
        simpa only [E,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] using (cross e he v)
      simp only [Hz]
      apply (block_laplace (twoCoord T hT he) f (fun j a => hY (a false) (a true) v)).trans
      exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨u,hu⟩ := laplace_union Z (fun _ => m) hLap (by simpa using budget)
  refine ⟨u,fun e v => ?_⟩
  have hn := (le_div_iff₀ hs).mp (by
    simpa only [Z,Y,div_eq_mul_inv,←Finset.sum_mul] using hu (e,v) :
      m/4≤(∑ x∈starts T T e, ((starts (A (u x)) (A (u (x+e))) v).card:ℝ))/s)
  have hh := assembly_count T (A ∘ u) e v
  have hr : (∑ x∈starts T T e, ((starts (A (u x)) (A (u (x+e))) v).card:ℝ))≤
      ((starts (assembly T (A ∘ u)) (assembly T (A ∘ u)) (e,v)).card:ℝ) := by exact_mod_cast hh
  exact (by linarith : m*s/4≤∑ x∈starts T T e, ((starts (A (u x)) (A (u (x+e))) v).card:ℝ)).trans hr

end Erdos142FiberPopulation

namespace Erdos142FiberMatching

open Finset Erdos142FiberCRT
open scoped Classical

variable {G : Type*} [CommRing G]

noncomputable def pick (T : Finset G) (h : G) : Finset G :=
  (starts T T h).filter fun x => x-h∉starts T T h

theorem pick_subset (T : Finset G) (h : G) : pick T h ⊆ starts T T h := filter_subset _ _

theorem pick_separated (T : Finset G) (h : G) {x y : G} (hx : x∈pick T h) (hy : y∈pick T h) :
    x≠y+h := by
  intro eq
  obtain ⟨_,h₁⟩ := mem_filter.mp hx
  apply h₁
  simpa only [eq,add_sub_cancel_right] using pick_subset T h hy

theorem no_three_pairs {T : Finset G} (hf : free 4 T) {x h : G} (hne : h≠0)
    (h₀ : x-h-h∈starts T T h) (h₁ : x-h∈starts T T h) (h₂ : x∈starts T T h) : False := by
  apply hne
  apply hf (x-h-h) h
  intro i hi
  interval_cases i
  · simpa only [Nat.cast_zero,zero_mul,add_zero] using ((starts_mem ..).mp h₀).1
  · convert ((starts_mem ..).mp h₁).1 using 1
    push_cast
    ring
  · convert ((starts_mem ..).mp h₂).1 using 1
    push_cast
    ring
  · convert ((starts_mem ..).mp h₂).2 using 1
    push_cast
    ring

theorem pick_count {T : Finset G} (hf : free 4 T) {h : G} (hh : h≠0) :
    (starts T T h).card ≤ 2*(pick T h).card := by
  let P := starts T T h
  let S := pick T h
  have sub : P⊆ S ∪ S.image (fun z => z+h) := by
    intro x hx
    by_cases h₁ : x-h∈P
    · have h₂ : x-h-h∉P := fun h₀ => no_three_pairs hf hh h₀ h₁ hx
      have hm : x-h∈S := mem_filter.mpr ⟨h₁,h₂⟩
      exact mem_union_right _ (mem_image.mpr ⟨x-h,hm,sub_add_cancel _ _⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h₁⟩)
  have H := (card_le_card sub).trans (card_union_le _ _)
  have hi : (S.image (fun z => z+h)).card≤S.card := card_image_le
  change P.card≤2*S.card
  omega

end Erdos142FiberMatching

namespace Erdos142FourPopulation

open Finset Erdos142FiberCRT Erdos142FiberMatching Erdos142FiberSampling Erdos142FiberPopulation
open scoped BigOperators Classical

variable {G F Ω : Type*} [CommRing G] [Field F] [Fintype G] [Fintype F] [Fintype Ω] [Nonempty Ω]
variable [DecidableEq G]

noncomputable def pairCoord (T : Finset G) (h : G) : ↥(pick T h) × Bool ↪ G where
  toFun z := if z.2 then z.1.val+h else z.1.val
  inj' := by
    rintro ⟨⟨x,hx⟩,b⟩ ⟨⟨y,hy⟩,c⟩ eq
    cases b <;> cases c
    · exact Prod.ext (Subtype.ext eq) rfl
    · exact (pick_separated T h hx hy eq).elim
    · exact (pick_separated T h hy hx eq.symm).elim
    · exact Prod.ext (Subtype.ext (add_right_cancel eq)) rfl

theorem simultaneous_four_fibers (T : Finset G) (hT : free 4 T) (A : Ω→Finset F)
    (s m : ℝ) (hs : 0<s)
    (hcard : ∀ a, ((A a).card : ℝ)≤s)
    (same : ∀ v : F, m ≤ (T.card:ℝ) *
      (𝔼 a : Ω, ((starts (A a) (A a) v).card:ℝ)/s))
    (cross : ∀ e : G, e≠0 → ∀ v : F, m ≤ (((starts T T e).card:ℝ)/2) *
      (𝔼 a : Ω×Ω, ((starts (A a.1) (A a.2) v).card:ℝ)/s))
    (budget : (Fintype.card (G×F):ℝ)*Real.exp (-m/4)<1) :
    ∃ u : G→Ω, ∀ e : G, ∀ v : F,
      m*s/4 ≤ ((starts (assembly T (A ∘ u)) (assembly T (A ∘ u)) (e,v)).card:ℝ) := by
  let Y (p q : Ω) (v : F) := ((starts (A p) (A q) v).card:ℝ)/s
  have hY (a b : Ω) (v : F) : Y a b v∈Set.Icc (0:ℝ) 1 := by
    have hle : (starts (A a) (A b) v).card ≤ (A a).card := starts_card_le _ _ _
    exact ⟨div_nonneg (by positivity) hs.le,(div_le_one hs).mpr ((Nat.cast_le.mpr hle).trans (hcard a))⟩
  let Z (u : G→Ω) (d : G×F) := ∑ x∈starts T T d.1,Y (u x) (u (x+d.1)) d.2
  have hLap (d : G×F) : (𝔼 u : G→Ω, Real.exp (-Z u d)) ≤ Real.exp (-m/2) := by
    rcases d with ⟨e,v⟩
    by_cases he : e=0
    · subst e
      let f (_i : ↥T) (a : Unit→Ω) := Y (a ()) (a ()) v
      have E (i : ↥T) : (𝔼 a : Unit→Ω, f i a)=(𝔼 a : Ω,Y a a v) :=
        Fintype.expect_equiv (Equiv.funUnique Unit Ω) _ _ (fun _ => rfl)
      have hzero : starts T T 0=T := by ext x; simp [starts]
      have Hz (u : G→Ω) : Z u (0,v)=∑ j : ↥T, f j (fun k => u (oneCoord T (j,k))) := by
        change (∑ x∈starts T T 0,Y (u x) (u (x+0)) v)=∑ j : ↥T,Y (u j.val) (u j.val) v
        rw [hzero]
        simpa only [add_zero] using (T.sum_coe_sort (fun x => Y (u x) (u x) v)).symm
      have hmean : m≤∑ j : ↥T, 𝔼 a : Unit→Ω, f j a := by
        simpa only [E,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] using (same v)
      simp only [Hz]
      apply (block_laplace (oneCoord T) f (fun j a => hY (a ()) (a ()) v)).trans
      exact Real.exp_le_exp.mpr (by linarith)
    · let R := pick T e
      let f (_i : ↥R) (a : Bool→Ω) := Y (a false) (a true) v
      have E (i : ↥R) : (𝔼 a : Bool→Ω, f i a)=(𝔼 a : Ω×Ω,Y a.1 a.2 v) :=
        Fintype.expect_equiv (Equiv.boolArrowEquivProd Ω) _ _ (fun _ => rfl)
      have Hz (u : G→Ω) : (∑ j : ↥R, f j (fun k => u (pairCoord T e (j,k))))≤Z u (e,v) := by
        change (∑ j : ↥R,Y (u j.val) (u (j.val+e)) v)≤∑ x∈starts T T e,Y (u x) (u (x+e)) v
        rw [R.sum_coe_sort (fun x => Y (u x) (u (x+e)) v)]
        exact sum_le_sum_of_subset_of_nonneg (pick_subset T e) (fun x _ _ => (hY _ _ _).1)
      have hmean : m≤∑ j : ↥R, 𝔼 a : Bool→Ω, f j a := by
        simp only [E,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
        apply (cross e he v).trans
        have H : ((starts T T e).card:ℝ)≤2*(R.card:ℝ) := by exact_mod_cast pick_count hT he
        exact mul_le_mul_of_nonneg_right (by linarith) (expect_nonneg (fun a _ => (hY a.1 a.2 v).1))
      calc
        _ ≤ 𝔼 u : G→Ω, Real.exp (-(∑ j : ↥R, f j (fun k => u (pairCoord T e (j,k))))) :=
          expect_le_expect (fun u _ => Real.exp_le_exp.mpr (neg_le_neg (Hz u)))
        _ ≤ _ := (block_laplace (pairCoord T e) f (fun _ a => hY (a false) (a true) v)).trans
          (Real.exp_le_exp.mpr (by linarith))
  obtain ⟨u,hu⟩ := laplace_union Z (fun _ => m) hLap (by simpa using budget)
  refine ⟨u,fun e v => ?_⟩
  have hn := (le_div_iff₀ hs).mp (by
    simpa only [Z,Y,div_eq_mul_inv,←Finset.sum_mul] using hu (e,v) :
      m/4≤(∑ x∈starts T T e, ((starts (A (u x)) (A (u (x+e))) v).card:ℝ))/s)
  have hh := assembly_count T (A ∘ u) e v
  have hr : (∑ x∈starts T T e, ((starts (A (u x)) (A (u (x+e))) v).card:ℝ))≤
      ((starts (assembly T (A ∘ u)) (assembly T (A ∘ u)) (e,v)).card:ℝ) := by exact_mod_cast hh
  exact (by linarith : m*s/4≤∑ x∈starts T T e, ((starts (A (u x)) (A (u (x+e))) v).card:ℝ)).trans hr

omit [DecidableEq G] in
theorem assembly_free_same {k : ℕ} {T : Finset G} (hT : free k T)
    (A : G→Finset F) (hA : ∀ x, free k (A x)) : free k (assembly T A) := by
  intro a d hall
  have h₁ : d.1=0 := hT a.1 d.1 (fun i hi => ((assembly_mem ..).mp (hall i hi)).1)
  have h₂ : d.2=0 := hA a.1 a.2 d.2 (fun i hi => by
    have h := ((assembly_mem ..).mp (hall i hi)).2
    change a.2+(i:F)*d.2∈A (a.1+(i:G)*d.1) at h
    simpa only [h₁,mul_zero,add_zero] using h)
  exact Prod.ext h₁ h₂

theorem affine_card_le (S : Finset F) (ab : F×F) : (fiber S ab).card≤S.card := by
  by_cases ha : ab.1=0
  · simp [fiber,ha]
  · apply card_le_card_of_injOn (fun x : F => ab.1*x+ab.2)
    · intro x hx
      simpa [fiber,ha] using hx
    · intro x _ y _ h
      exact mul_left_cancel₀ ha (add_right_cancel h)

/-- A cyclic four-free label and the two expected intersection bounds deliver the actual
cyclic anchor. The first modulus may be composite. -/
theorem cyclic_anchor {b p : ℕ} [NeZero b] [Fact p.Prime] (hc : b.Coprime p)
    (T : Finset (ZMod b)) (hT : free 4 T) (S : Finset (ZMod p)) (hS : free 4 S)
    (m : ℝ) (hs : 0<(S.card:ℝ))
    (same : ∀ v : ZMod p, m ≤ (T.card:ℝ) *
      (𝔼 a : ZMod p × ZMod p, ((starts (fiber S a) (fiber S a) v).card:ℝ)/(S.card:ℝ)))
    (cross : ∀ e : ZMod b, e≠0 → ∀ v : ZMod p, m ≤ (((starts T T e).card:ℝ)/2) *
      (𝔼 a : (ZMod p × ZMod p) × (ZMod p × ZMod p),
        ((starts (fiber S a.1) (fiber S a.2) v).card:ℝ)/(S.card:ℝ)))
    (budget : (Fintype.card (ZMod b × ZMod p):ℝ)*Real.exp (-m/4)<1) :
    ∃ C : Finset (ZMod (b*p)), free 4 C ∧ ∀ h, m*(S.card:ℝ)/4 ≤ ((starts C C h).card:ℝ) := by
  obtain ⟨u,hu⟩ := simultaneous_four_fibers T hT (fiber S) S.card m hs
    (fun a => by exact_mod_cast affine_card_le S a) same cross budget
  let U := assembly T (fiber S ∘ u)
  refine ⟨pull hc U,pull_free hc U (assembly_free_same hT _ (fun x => affine_free (by decide) hS (u x))),?_⟩
  intro h
  let v := ZMod.chineseRemainder hc h
  apply (hu v.1 v.2).trans
  exact_mod_cast pull_count hc U h

end Erdos142FourPopulation

-- Finite affine intersection identities contributed by the event working group.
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

theorem sum_self_shift (S : Finset F) {v : F} (hv : v≠0) :
    ∑ u : F × F, ∑ x : F, active S u x * active S u (x+v) =
      (Fintype.card F : ℝ) * ((S.card : ℝ)^2-S.card) := by
  classical
  rw [sum_comm]
  have h (x : F) : x ≠ x+v := by simpa using hv
  simp [sum_active_two S (h _),mul_sub]

theorem sum_zero_shift (S : Finset F) :
    ∑ u : F × F, ∑ x : F, active S u x * active S u x =
      (Fintype.card F : ℝ) * (((Fintype.card F : ℝ)-1)*S.card) := by
  classical
  have idemp (u : F × F) (x : F) : active S u x*active S u x=active S u x := by
    by_cases hu : u.1=0 <;> simp [active,hu,←sq,indicator_sq]
  rw [sum_comm]
  simp [idemp,sum_active]

theorem sum_independent_shift (S : Finset F) (v : F) :
    ∑ uv : (F × F) × (F × F), ∑ x : F, active S uv.1 x * active S uv.2 (x+v) =
      (Fintype.card F : ℝ) * (((Fintype.card F : ℝ)-1)*S.card)^2 := by
  classical
  rw [sum_comm]
  have inner (x : F) : (∑ uv : (F × F) × (F × F), active S uv.1 x * active S uv.2 (x+v)) =
      ((Fintype.card F - 1 : ℝ) * S.card)^2 := by
    rw [Fintype.sum_prod_type]
    simp only [←mul_sum, ←sum_mul, sum_active, pow_two]
  simp [inner]

end Erdos142AffineSampling

namespace Erdos142AffineCardMeans

open Finset Erdos142FiberCRT Erdos142FourPopulation
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]

theorem indicator_dot (A B : Finset F) (v : F) :
    (∑ x : F, (if x∈A then (1:ℝ) else 0)*(if x+v∈B then 1 else 0))=(starts A B v).card := by
  calc
    _ = ∑ x : F, (if x∈starts A B v then (1:ℝ) else 0) := by
      apply sum_congr rfl
      intro x _
      by_cases hx : x∈A <;> by_cases hy : x+v∈B <;> simp [starts_mem,hx,hy]
    _ = _ := by simp

theorem self_rate (S : Finset F) (hs : 2≤S.card) (v : F)
    (hzero : (∑ a : F×F, ((starts (fiber S a) (fiber S a) 0).card:ℝ)) =
       (Fintype.card F : ℝ)*(((Fintype.card F : ℝ)-1)*S.card))
    (hpos : v≠0 → (∑ a : F×F, ((starts (fiber S a) (fiber S a) v).card:ℝ)) =
      (Fintype.card F : ℝ)*((S.card:ℝ)^2-S.card)) :
    (S.card:ℝ)/(2*(Fintype.card F:ℝ)) ≤
      𝔼 a : F×F, (((starts (fiber S a) (fiber S a) v).card:ℝ)/(S.card:ℝ)) := by
  let s : ℝ := S.card
  let p : ℝ := Fintype.card F
  have hs2 : 2≤s := by dsimp [s]; exact_mod_cast hs
  have hsp : s≤p := by dsimp [s,p]; exact_mod_cast Finset.card_le_univ S
  have hs0 : 0<s := by linarith
  have hp : 0<p := by linarith
  change s/(2*p)≤_
  rw [Fintype.expect_eq_sum_div_card]
  simp only [div_eq_mul_inv,←Finset.sum_mul,Fintype.card_prod,Nat.cast_mul]
  by_cases hv : v=0
  · subst v
    rw [hzero]
    change s*(2*p)⁻¹≤p*((p-1)*s)*s⁻¹*(p*p)⁻¹
    field_simp
    nlinarith
  · rw [hpos hv]
    change s*(2*p)⁻¹≤p*(s^2-s)*s⁻¹*(p*p)⁻¹
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hs2) hs0.le]

theorem cross_rate (S : Finset F) (hs : 2≤S.card) (v : F)
    (hsum : (∑ a : (F×F)×(F×F), ((starts (fiber S a.1) (fiber S a.2) v).card:ℝ)) =
      (Fintype.card F : ℝ)*(((Fintype.card F : ℝ)-1)*S.card)^2) :
    (S.card:ℝ)/(4*(Fintype.card F:ℝ)) ≤
      𝔼 a : (F×F)×(F×F), (((starts (fiber S a.1) (fiber S a.2) v).card:ℝ)/(S.card:ℝ)) := by
  let s : ℝ := S.card
  let p : ℝ := Fintype.card F
  have hs2 : 2≤s := by dsimp [s]; exact_mod_cast hs
  have hsp : s≤p := by dsimp [s,p]; exact_mod_cast Finset.card_le_univ S
  have hs0 : 0<s := by linarith
  have hp : 0<p := by linarith
  have hp2 : p≤2*(p-1) := by linarith
  have hsq := pow_le_pow_left₀ hp.le hp2 2
  rw [Fintype.expect_eq_sum_div_card]
  simp only [div_eq_mul_inv,←Finset.sum_mul,Fintype.card_prod,Nat.cast_mul,hsum]
  change s*(4*p)⁻¹≤p*((p-1)*s)^2*s⁻¹*(p*p*(p*p))⁻¹
  calc
    _ = (s*p^2)/(4*p^3) := by field_simp
    _ ≤ (s*(2*(p-1))^2)/(4*p^3) := by gcongr
    _ = _ := by field_simp; ring

theorem quantitative_cyclic_anchor {b p : ℕ} [NeZero b] [Fact p.Prime] (hc : b.Coprime p)
    (T : Finset (ZMod b)) (hT : free 4 T) (S : Finset (ZMod p)) (hS : free 4 S)
    (hs : 2≤S.card) (ρ : ℝ) (hρ : 0≤ρ) (hlabels : ∀ e, ρ≤((starts T T e).card:ℝ))
    (same : ∀ v : ZMod p, (S.card:ℝ)/(2*p) ≤
      𝔼 a : ZMod p×ZMod p, (((starts (fiber S a) (fiber S a) v).card:ℝ)/(S.card:ℝ)))
    (cross : ∀ v : ZMod p, (S.card:ℝ)/(4*p) ≤
      𝔼 a : (ZMod p×ZMod p)×(ZMod p×ZMod p),
        (((starts (fiber S a.1) (fiber S a.2) v).card:ℝ)/(S.card:ℝ)))
    (budget : (b:ℝ)*p*Real.exp (-(ρ*S.card/(32*p)))<1) :
    ∃ C : Finset (ZMod (b*p)), free 4 C ∧ ∀ h, ρ*(S.card:ℝ)^2/(32*p) ≤ ((starts C C h).card:ℝ) := by
  let s : ℝ := S.card
  let q : ℝ := p
  have hq : 0<q := by dsimp [q]; exact_mod_cast (Fact.out : p.Prime).pos
  have hs0 : 0<s := by dsimp [s]; exact_mod_cast (by omega : 0<S.card)
  let m := ρ*s/(8*q)
  have hm : m/4=ρ*s/(32*q) := by dsimp [m]; ring
  have hm' : m*s/4=ρ*s^2/(32*q) := by dsimp [m]; ring
  have hzero : starts T T 0 = T := by ext; simp [starts]
  have hTρ := hlabels 0
  rw [hzero] at hTρ
  obtain ⟨C,hC,hcounts⟩ := cyclic_anchor hc T hT S hS m hs0 (fun v => by
    calc
      m ≤ ρ*(s/(2*q)) := by
        rw [show m=(ρ*(s/(2*q)))/4 by dsimp [m]; ring]
        linarith [show 0≤ρ*(s/(2*q)) by positivity]
      _ ≤ _ := mul_le_mul hTρ (same v) (by positivity) (by positivity)) (fun e _ v => by
    calc
      m = (ρ/2)*(s/(4*q)) := by dsimp [m]; ring
      _ ≤ _ := mul_le_mul (by exact div_le_div_of_nonneg_right (hlabels e) (by norm_num)) (cross v)
        (by positivity) (by positivity)) (by
    simpa only [Fintype.card_prod,ZMod.card,Nat.cast_mul,neg_div,hm] using budget)
  exact ⟨C,hC,fun h => hm'.ge.trans (hcounts h)⟩

end Erdos142AffineCardMeans

namespace Erdos142AffineCyclicStep

open Finset Erdos142FiberCRT Erdos142AffineSampling Erdos142AffineCardMeans
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]

theorem active_fiber (S : Finset F) (u : F×F) (x : F) :
    active S u x = if x∈fiber S u then (1:ℝ) else 0 := by
  by_cases hu : u.1=0
  · simp [active,fiber,hu]
  · by_cases hm : u.1*x+u.2∈S <;> simp [active,indicator,ev,fiber,hu,hm]

theorem count_dot (S : Finset F) (a b : F×F) (v : F) :
    ((starts (fiber S a) (fiber S b) v).card:ℝ)=
      ∑ x : F, active S a x * active S b (x+v) := by
  simp only [active_fiber]
  exact (indicator_dot _ _ _).symm

/-- All constants are numerical. The only growth requirement is the explicit union-bound budget. -/
theorem cyclic_step {b p : ℕ} [NeZero b] [Fact p.Prime] (hc : b.Coprime p)
    (T : Finset (ZMod b)) (hT : free 4 T) (S : Finset (ZMod p)) (hS : free 4 S)
    (hs : 2≤S.card) (ρ : ℝ) (hρ : 0≤ρ) (hlabels : ∀ e, ρ≤((starts T T e).card:ℝ))
    (budget : (b:ℝ)*p*Real.exp (-(ρ*S.card/(32*p)))<1) :
    ∃ C : Finset (ZMod (b*p)), free 4 C ∧ ∀ h, ρ*(S.card:ℝ)^2/(32*p) ≤ ((starts C C h).card:ℝ) := by
  apply quantitative_cyclic_anchor hc T hT S hS hs ρ hρ hlabels _ _ budget
  · intro v
    simpa only [ZMod.card] using self_rate S hs v
      (by simpa only [count_dot,add_zero] using sum_zero_shift S)
      (fun hv => by simpa only [count_dot] using sum_self_shift S hv)
  · intro v
    simpa only [ZMod.card] using cross_rate S hs v
      (by simpa only [count_dot] using sum_independent_shift S v)

end Erdos142AffineCyclicStep

namespace Erdos142DigitPower

open Finset Erdos142FiberCRT
open scoped Classical

def upperDigits (b : ℕ) (D : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | t+1 => (range (b*b^t)).filter fun x => x%b∈D ∧ x/b∈upperDigits b D t

def startsNat (M : ℕ) (A : Finset ℕ) (h : ℕ) : Finset ℕ :=
  A.filter fun x => (x+h)%M∈A

theorem bounded {b t x : ℕ} {D : Finset ℕ} (hx : x∈upperDigits b D t) : x<b^t := by
  cases t with
  | zero => simpa [upperDigits] using hx
  | succ t => simpa only [pow_succ'] using mem_range.mp (mem_filter.mp hx).1

theorem succ_mem (b t x : ℕ) (D : Finset ℕ) :
    x∈upperDigits b D (t+1) ↔ x<b*b^t ∧ x%b∈D ∧ x/b∈upperDigits b D t := by simp [upperDigits]

theorem mod_succ_mem {b : ℕ} (hb : 0<b) (t x : ℕ) (D : Finset ℕ) :
    x%(b*b^t)∈upperDigits b D (t+1) ↔ x%b∈D ∧ (x/b)%(b^t)∈upperDigits b D t := by
  rw [succ_mem,Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _),Nat.mod_mul_right_div_self]
  simp [Nat.mod_lt _ (Nat.mul_pos hb (pow_pos hb t))]

theorem free_digits {b k : ℕ} (hb : 0<b) {D : Finset ℕ}
    (hD : ∀ a d : ℕ, (∀ i<k,(a+i*d)%b∈D) → d%b=0) (t a d : ℕ)
    (H : ∀ i<k, (a+i*d)%(b^t)∈upperDigits b D t) : d%(b^t)=0 := by
  induction t generalizing a d with
  | zero => exact Nat.mod_one _
  | succ t ih =>
    simp only [pow_succ' b t,mod_succ_mem hb] at H
    obtain ⟨e,hde⟩ := Nat.dvd_of_mod_eq_zero (hD a d (fun i hi => (H i hi).1))
    have hh := ih (a/b) e (fun i hi => by
      simpa only [hde,Nat.mul_left_comm i b e,Nat.add_mul_div_left _ _ hb] using (H i hi).2)
    exact Nat.mod_eq_zero_of_dvd (by rw [pow_succ',hde]; exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero hh))

theorem count_digits {b ρ : ℕ} (hb : 0<b) {D : Finset ℕ} (hd : ∀ z∈D, z<b)
    (rich : ∀ h, ρ≤(startsNat b D h).card) (t h : ℕ) :
    ρ^t≤(startsNat (b^t) (upperDigits b D t) h).card := by
  induction t generalizing h with
  | zero => simp [startsNat,upperDigits,Nat.mod_one]
  | succ t ih =>
    let L := startsNat b D h
    let K (z : ℕ) := startsNat (b^t) (upperDigits b D t) ((z+h)/b)
    calc
      ρ^(t+1) = ρ*ρ^t := pow_succ' _ _
      _ ≤ L.card*ρ^t := Nat.mul_le_mul_right _ (rich h)
      _ = ∑ _z∈L,ρ^t := by simp
      _ ≤ ∑ z∈L,(K z).card := sum_le_sum (fun z _ => ih ((z+h)/b))
      _ = (L.sigma K).card := (card_sigma _ _).symm
      _ ≤ _ := by
        apply card_le_card_of_injOn (fun z : (_ : ℕ) × ℕ => z.1+b*z.2)
        · rintro ⟨z,u⟩ hm
          obtain ⟨hz,hu⟩ := mem_sigma.mp hm
          obtain ⟨hD,hDh⟩ := mem_filter.mp hz
          obtain ⟨hU,hUh⟩ := mem_filter.mp hu
          have lo : z<b := hd z hD
          have hi : u<b^t := bounded hU
          have bound := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hi)
          rw [Nat.mul_succ] at bound
          apply mem_filter.mpr
          constructor
          · change z+b*u∈upperDigits b D (t+1)
            apply (succ_mem ..).mpr
            exact ⟨by omega,by simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo] using hD,
              by simpa only [Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt lo,Nat.zero_add] using hU⟩
          · rw [pow_succ']
            apply (mod_succ_mem hb ..).mpr
            change (z+b*u+h)%b∈D ∧ (z+b*u+h)/b%b^t∈upperDigits b D t
            rw [show z+b*u+h=z+h+b*u by omega,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hb]
            exact ⟨hDh,by simpa only [Nat.add_comm] using hUh⟩
        · rintro ⟨x,u⟩ hx ⟨y,v⟩ hy he
          have hx' : x<b := hd x (mem_filter.mp (mem_sigma.mp hx).1).1
          have hy' : y<b := hd y (mem_filter.mp (mem_sigma.mp hy).1).1
          change x+b*u=y+b*v at he
          have low (a z : ℕ) (ha : a<b) : (a+b*z)%b=a := by
            rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
          have loweq : x=y := by
            simpa only [low x u hx',low y v hy'] using congrArg (fun v => v%b) he
          subst y
          obtain rfl : u=v := Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel he)
          rfl

noncomputable def residueSet {b : ℕ} (T : Finset (ZMod b)) : Finset ℕ := T.image ZMod.val

theorem residue_iff {b : ℕ} [NeZero b] (T : Finset (ZMod b)) (x : ℕ) :
    x∈residueSet T ↔ x<b ∧ (x:ZMod b)∈T := by
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact ⟨z.val_lt,by simpa only [ZMod.natCast_zmod_val] using hz⟩
  · rintro ⟨hlt,hm⟩
    exact mem_image.mpr ⟨(x:ZMod b),hm,ZMod.val_natCast_of_lt hlt⟩

noncomputable def powerAlphabet {b : ℕ} (T : Finset (ZMod b)) (t : ℕ) : Finset (ZMod (b^t)) :=
  (upperDigits b (residueSet T) t).image (fun x : ℕ => (x:ZMod (b^t)))

theorem mem_power {b : ℕ} [NeZero b] (T : Finset (ZMod b)) (t : ℕ) (z : ZMod (b^t)) :
    z∈powerAlphabet T t ↔ z.val∈upperDigits b (residueSet T) t := by
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    simpa only [ZMod.val_natCast_of_lt (bounded hx)] using hx
  · intro h
    exact mem_image.mpr ⟨z.val,h,ZMod.natCast_zmod_val z⟩

theorem power_free {b k : ℕ} [NeZero b] {T : Finset (ZMod b)} (hT : free k T) (t : ℕ) :
    free k (powerAlphabet T t) := by
  have hbase (a d : ℕ) (hall : ∀ i<k,(a+i*d)%b∈residueSet T) : d%b=0 := by
    apply Nat.mod_eq_zero_of_dvd
    apply (ZMod.natCast_eq_zero_iff d b).mp
    apply hT (a:ZMod b)
    intro i hi
    simpa only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul] using ((residue_iff T _).mp (hall i hi)).2
  intro a d hall
  have hh := free_digits (NeZero.pos b) hbase t a.val d.val (fun i hi => by
    have h := (mem_power T t _).mp (hall i hi)
    have e : ((a.val+i*d.val : ℕ):ZMod (b^t))=a+(i:ZMod (b^t))*d := by simp
    rwa [← e,ZMod.val_natCast] at h)
  apply ZMod.val_injective (b^t)
  simpa only [ZMod.val_zero,Nat.mod_eq_of_lt d.val_lt] using hh

theorem power_count {b ρ : ℕ} [NeZero b] {T : Finset (ZMod b)}
    (rich : ∀ h, ρ≤(starts T T h).card) (t : ℕ) (h : ZMod (b^t)) :
    ρ^t≤(starts (powerAlphabet T t) (powerAlphabet T t) h).card := by
  have hh (n : ℕ) : ρ≤(startsNat b (residueSet T) n).card := by
    apply (rich (n:ZMod b)).trans
    apply card_le_card_of_injOn (ZMod.val : ZMod b→ℕ)
    · intro z hz
      obtain ⟨h₁,h₂⟩ := (starts_mem ..).mp hz
      apply mem_filter.mpr
      exact ⟨mem_image_of_mem _ h₁,(residue_iff T _).mpr ⟨Nat.mod_lt _ (NeZero.pos b),by
        simpa only [ZMod.natCast_mod,Nat.cast_add,ZMod.natCast_zmod_val] using h₂⟩⟩
    · exact (ZMod.val_injective b).injOn
  apply (count_digits (NeZero.pos b) (fun z hz => ((residue_iff T z).mp hz).1) hh t h.val).trans
  apply card_le_card_of_injOn (fun x : ℕ => (x:ZMod (b^t)))
  · intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    apply (starts_mem ..).mpr
    refine ⟨mem_image_of_mem _ h₁,(mem_power _ _ _).mpr ?_⟩
    have e : ((x+h.val : ℕ):ZMod (b^t))=(x:ZMod (b^t))+h := by simp
    rwa [←e,ZMod.val_natCast]
  · intro x hx y hy he
    have h₁ := bounded (mem_filter.mp hx).1
    have h₂ := bounded (mem_filter.mp hy).1
    simpa only [ZMod.val_natCast_of_lt h₁,ZMod.val_natCast_of_lt h₂] using congrArg ZMod.val he

theorem raw_card {b : ℕ} (hb : 0<b) (D : Finset ℕ) (hD : ∀ z∈D,z<b) (t : ℕ) :
    (upperDigits b D t).card=D.card^t := by
  induction t with
  | zero => simp [upperDigits]
  | succ t ih =>
    let X := D ×ˢ upperDigits b D t
    let f (z : ℕ×ℕ) := z.1+b*z.2
    have H : X.image f=upperDigits b D (t+1) := by
      ext x
      constructor
      · intro hx
        obtain ⟨⟨a,z⟩,hz,rfl⟩ := mem_image.mp hx
        obtain ⟨ha,hu⟩ := mem_product.mp hz
        have lo : a<b := hD a ha
        have hi : z<b^t := bounded hu
        have hlt := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hi)
        rw [Nat.mul_succ] at hlt
        apply (succ_mem ..).mpr
        change a+b*z<b*b^t ∧ (a+b*z)%b∈D ∧ (a+b*z)/b∈upperDigits b D t
        exact ⟨by omega,by simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo] using ha,
          by simpa only [Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt lo,Nat.zero_add] using hu⟩
      · intro hx
        obtain ⟨_,ha,hu⟩ := (succ_mem _ _ _ _).mp hx
        exact mem_image.mpr ⟨(x%b,x/b),mem_product.mpr ⟨ha,hu⟩,Nat.mod_add_div _ _⟩
    have inj : Set.InjOn f X := by
      rintro ⟨a,z⟩ hx ⟨c,w⟩ hy he
      have ha := hD a (mem_product.mp hx).1
      have hc := hD c (mem_product.mp hy).1
      change a+b*z=c+b*w at he
      have low (u v : ℕ) (hlt : u<b) : (u+b*v)%b=u := by
        rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]
      obtain rfl : a=c := by simpa only [low a z ha,low c w hc] using congrArg (fun r => r%b) he
      obtain rfl : z=w := Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel he)
      rfl
    rw [←H,card_image_of_injOn inj,card_product,ih,pow_succ']

theorem power_card {b : ℕ} [NeZero b] (T : Finset (ZMod b)) (t : ℕ) :
    (powerAlphabet T t).card=T.card^t := by
  have hj : Set.InjOn (fun x : ℕ => (x:ZMod (b^t))) (upperDigits b (residueSet T) t) := by
    intro x hx y hy he
    simpa only [ZMod.val_natCast_of_lt (bounded hx),ZMod.val_natCast_of_lt (bounded hy)] using congrArg ZMod.val he
  rw [powerAlphabet,card_image_of_injOn hj,raw_card (NeZero.pos b) _ (fun z hz => ((residue_iff T z).mp hz).1),
    residueSet,card_image_of_injective _ (ZMod.val_injective b)]

end Erdos142DigitPower

namespace Erdos142Digits17

open Finset Erdos142FiberCRT Erdos142DigitPower

def base : Finset (ZMod 17) := {1,2,4,8,9,13,15,16}

theorem base_card : base.card=8 := by decide

theorem base_free : free 4 base := by
  have check : ∀ a d : ZMod 17, a∈base → a+d∈base → a+2*d∈base → a+3*d∈base → d=0 := by decide
  intro a d h
  exact check a d (by simpa using h 0 (by decide)) (by simpa using h 1 (by decide))
    (by simpa using h 2 (by decide)) (by simpa using h 3 (by decide))

theorem base_count (e : ZMod 17) : 3≤(starts base base e).card := by
  have check : ∀ h : ZMod 17, 3≤(base.filter (fun x => x+h∈base)).card := by decide
  have eq : starts base base e = base.filter (fun x => x+e∈base) := by ext; simp [starts_mem]
  rw [eq]
  exact check e

theorem digit_power (t : ℕ) :
    ∃ T : Finset (ZMod (17^t)), free 4 T ∧ T.card=8^t ∧ ∀ h, 3^t ≤ (starts T T h).card :=
  ⟨powerAlphabet base t,power_free base_free t,by rw [power_card,base_card],power_count base_count t⟩

end Erdos142Digits17

namespace Erdos142TwoStage

open Finset Erdos142FiberCRT Erdos142DigitPower Erdos142AffineCyclicStep

theorem powered_seed {b p : ℕ} [NeZero b] [Fact p.Prime] (hc : b.Coprime p)
    (T : Finset (ZMod b)) (hT : free 4 T) (S : Finset (ZMod p)) (hS : free 4 S)
    (hs : 2≤S.card) (ρ : ℝ) (hρ : 0≤ρ) (hlabels : ∀ e, ρ≤((starts T T e).card:ℝ))
    (budget : (b:ℝ)*p*Real.exp (-(ρ*S.card/(32*p)))<1) :
    ∃ C : Finset (ZMod (b*p)), free 4 C ∧
      ∀ t : ℕ, free 4 (powerAlphabet C t) ∧
        (powerAlphabet C t).card=C.card^t ∧
        ∀ h, (⌊ρ*(S.card:ℝ)^2/(32*p)⌋₊)^t≤(starts (powerAlphabet C t) (powerAlphabet C t) h).card := by
  obtain ⟨C,hC,counts⟩ := cyclic_step hc T hT S hS hs ρ hρ hlabels budget
  refine ⟨C,hC,fun t => ⟨power_free hC t,power_card C t,power_count (fun h => ?_) t⟩⟩
  have hm := (Nat.floor_le (show 0≤ρ*(S.card:ℝ)^2/(32*p) by positivity)).trans (counts h)
  exact_mod_cast hm

/-- The explicit 17-adic alphabet yields a four-free cyclic seed of arbitrarily reusable finite digit depth. -/
theorem seed17 {p : ℕ} [Fact p.Prime] (a : ℕ) (hc : (17^a).Coprime p)
    (S : Finset (ZMod p)) (hS : free 4 S) (hs : 2≤S.card)
    (budget : ((17^a:ℕ):ℝ)*p*Real.exp (-(((3^a:ℕ):ℝ)*S.card/(32*p)))<1) :
    ∃ C : Finset (ZMod (17^a*p)), free 4 C ∧
      ∀ t : ℕ, free 4 (powerAlphabet C t) ∧
        (powerAlphabet C t).card=C.card^t ∧
        ∀ h, (⌊((3^a:ℕ):ℝ)*(S.card:ℝ)^2/(32*p)⌋₊)^t≤
          (starts (powerAlphabet C t) (powerAlphabet C t) h).card := by
  obtain ⟨T,hT,_,rich⟩ := Erdos142Digits17.digit_power a
  exact powered_seed hc T hT S hS hs (3^a:ℕ) (by positivity) (fun h => by exact_mod_cast rich h) budget

/-- Two successive affine constructions with an intervening digit power. -/
theorem two_steps {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (a t : ℕ)
    (h₁ : (17^a).Coprime p) (h₂ : ((17^a*p)^t).Coprime q)
    (S : Finset (ZMod p)) (hS : free 4 S) (hs : 2≤S.card)
    (W : Finset (ZMod q)) (hW : free 4 W) (hw : 2≤W.card)
    (budget₁ : ((17^a:ℕ):ℝ)*p*Real.exp (-(((3^a:ℕ):ℝ)*S.card/(32*p)))<1)
    (R : ℕ) (hR : R=⌊((3^a:ℕ):ℝ)*(S.card:ℝ)^2/(32*p)⌋₊)
    (budget₂ : (((17^a*p)^t:ℕ):ℝ)*q*Real.exp (-(((R^t:ℕ):ℝ)*W.card/(32*q)))<1) :
    ∃ U : Finset (ZMod ((17^a*p)^t*q)), free 4 U ∧ ∀ h,
      ((R^t:ℕ):ℝ)*(W.card:ℝ)^2/(32*q)≤((starts U U h).card:ℝ) := by
  obtain ⟨C,_,all⟩ := seed17 a h₁ S hS hs budget₁
  obtain ⟨hC,_,hcount⟩ := all t
  rw [←hR] at hcount
  exact cyclic_step h₂ (powerAlphabet C t) hC W hW hw (R^t:ℕ) (by positivity)
    (fun h => by exact_mod_cast hcount h) budget₂

end Erdos142TwoStage

namespace Erdos142GoodAlphabet

open Finset Erdos142FiberCRT Erdos142AffineCyclicStep

/-- A three-term-free extremizer embeds faithfully in a sufficiently long cyclic group. -/
theorem roth_fiber {N p : ℕ} (h : 2*N<p) :
    ∃ S : Finset (ZMod p), free 4 S ∧ S.card=rothNumberNat N := by
  classical
  obtain ⟨A,hA,hcard,hf⟩ := rothNumberNat_spec N
  have bound {x} (hx : x∈A) : x<N := mem_range.mp (hA hx)
  refine ⟨A.image (fun x : ℕ => (x:ZMod p)),?_,?_⟩
  · intro a d hall
    obtain ⟨x,hx,ex⟩ := mem_image.mp (hall 0 (by decide))
    obtain ⟨y,hy,ey⟩ := mem_image.mp (hall 1 (by decide))
    obtain ⟨z,hz,ez⟩ := mem_image.mp (hall 2 (by decide))
    norm_num at ex ey ez
    have eq : ((x+z:ℕ):ZMod p)=((y+y:ℕ):ZMod p) := by push_cast; rw [ex,ey,ez]; ring
    have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp eq
    have hr : x+z=y+y := by
      have := bound hx
      have := bound hy
      have := bound hz
      simpa only [Nat.mod_eq_of_lt (by omega : x+z<p),Nat.mod_eq_of_lt (by omega : y+y<p)] using hm
    have hxy := hf hx hy hz hr
    rw [←hxy,ex] at ey
    exact (add_left_cancel (show a+d=a+0 by simpa using ey.symm) : d=0)
  · rw [←hcard]
    apply card_image_of_injOn
    intro x hx y hy hxy
    have hm := (ZMod.natCast_eq_natCast_iff' x y p).mp hxy
    simpa only [Nat.mod_eq_of_lt (by have := bound hx; omega : x<p),
      Nat.mod_eq_of_lt (by have := bound hy; omega : y<p)] using hm

theorem log_two_range : 1/2 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  constructor
  · have h := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  · linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

private theorem roz (m : ℕ) :
    let N : ℕ := 2^(m^2)
    (N:ℝ) ≤ (rothNumberNat N:ℝ) * 2^(8*m) := by
  intro N
  have hlog : Real.log (N:ℝ)=(m:ℝ)^2*Real.log 2 := by simp [N,Real.log_pow]
  have hs := Real.sq_sqrt (Real.log_nonneg (show (1:ℝ)≤N by
    exact_mod_cast (Nat.one_le_pow _ 2 (by decide) : 1≤2^(m^2))))
  rw [hlog] at hs
  have hsqrt : Real.sqrt (Real.log (N:ℝ)) ≤ m := by
    rw [hlog]
    nlinarith [sq_nonneg (m:ℝ), mul_le_mul_of_nonneg_left log_two_range.2 (sq_nonneg (m:ℝ)),
      Nat.cast_nonneg (α:=ℝ) m, Real.sqrt_nonneg ((m:ℝ)^2 * Real.log 2)]
  have hexp : Real.exp (4*Real.sqrt (Real.log (N:ℝ))) ≤ (2:ℝ)^(8*m) := by
    apply (Real.log_le_log_iff (Real.exp_pos _) (by positivity)).mp
    rw [Real.log_exp,Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right log_two_range.1 (Nat.cast_nonneg (α:=ℝ) m)]
  have h := Behrend.roth_lower_bound (N:=N)
  rw [show -4*Real.sqrt (Real.log (N:ℝ))= -(4*Real.sqrt (Real.log (N:ℝ))) by ring,
    Real.exp_neg,←div_eq_mul_inv] at h
  exact ((div_le_iff₀ (Real.exp_pos _)).mp h).trans
    (mul_le_mul_of_nonneg_left hexp (by positivity))

/-- Every tolerance admits a single finite four-term-free cyclic alphabet whose
minimum difference multiplicity has logarithm arbitrarily close to the logarithm of the period. -/
theorem good_alphabet {η : ℝ} (hη : 0<η) :
    ∃ b ρ : ℕ, 2≤b ∧ 2≤ρ ∧ ∃ T : Finset (ZMod b),
      free 4 T ∧ (∀ h, ρ≤(starts T T h).card) ∧ Real.log b / Real.log ρ ≤ 1+η := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (2048:ℝ) (4096/η))
  have hmR : (2048:ℝ) ≤ m := (le_max_left _ _).trans hm.le
  have hmN : 2048≤m := by exact_mod_cast hmR
  have wide : (4096:ℝ)≤η*m := by
    have h := (div_le_iff₀ hη).mp ((le_max_right _ _).trans hm.le)
    linarith
  let N : ℕ := 2^(m^2)
  let a := 64*m
  let C : ℕ := 2^(8*m+2)
  have hCN : C≤N := Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.mul_le_mul_right m hmN])
  have h17 : 17<N := by
    have h : 2^5≤N := Nat.pow_le_pow_right (by decide) (by nlinarith)
    omega
  obtain ⟨p,hp,pl,pu⟩ := Nat.exists_prime_lt_and_le_two_mul (2*N) (by omega)
  let : Fact p.Prime := ⟨hp⟩
  have cop : (17^a).Coprime p :=
    ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0<17) (by omega))).symm).pow_left a
  obtain ⟨S,hS,sc⟩ := roth_fiber pl
  have dn := roz m
  change (N:ℝ) ≤ (rothNumberNat N:ℝ)*2^(8*m) at dn
  rw [←sc] at dn
  have size : (p:ℝ) ≤ S.card*C := by
    have hpN : (p:ℝ) ≤ 4*N := by exact_mod_cast (show p≤4*N by omega)
    have hc : (C:ℝ) = 2^(8*m)*4 := by simp [C,pow_add]
    rw [hc]
    linarith
  have hs : 2≤S.card := by
    by_contra! h
    have hnat : p≤S.card*C := by exact_mod_cast size
    have small := Nat.mul_le_mul_right C (show S.card≤1 by omega)
    omega
  have hgain : 32*C^2 ≤ 3^a := by
    calc
      32*C^2 = 2^(5+(8*m+2)*2) := by rw [pow_add 2 5 ((8*m+2)*2),pow_mul 2 (8*m+2) 2]; rfl
      _ ≤ 2^a := Nat.pow_le_pow_right (by decide) (by dsimp [a]; omega)
      _ ≤ 3^a := Nat.pow_le_pow_left (by decide) _
  have gain : 32*(C:ℝ)^2 ≤ (3^a:ℕ) := by exact_mod_cast hgain
  have ppos : (0:ℝ)<p := by exact_mod_cast hp.pos
  have spos : (0:ℝ)<S.card := by exact_mod_cast (show 0<S.card by omega)
  have cpos : (0:ℝ)<C := by dsimp [C]; positivity
  have output : (p:ℝ) ≤ ((3^a:ℕ):ℝ)*S.card^2/(32*p) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [pow_le_pow_left₀ ppos.le size 2,
      mul_le_mul_of_nonneg_right gain (sq_nonneg (S.card:ℝ))]
  have rate : (C:ℝ) ≤ ((3^a:ℕ):ℝ)*S.card/(32*p) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left size (show (0:ℝ)≤32*C by positivity),
      mul_le_mul_of_nonneg_right gain spos.le]
  have logN : Real.log (N:ℝ)=(m:ℝ)^2*Real.log 2 := by simp [N,Real.log_pow]
  have Npos : (0:ℝ)<N := by dsimp [N]; positivity
  have logp : Real.log p ≤ 3 + (m:ℝ)^2 := by
    have hpN : (p:ℝ) ≤ 4*N := by exact_mod_cast (show p≤4*N by omega)
    have hh := Real.log_le_log ppos hpN
    rw [Real.log_mul (by norm_num) Npos.ne',logN] at hh
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),
      mul_le_mul_of_nonneg_left log_two_range.2 (sq_nonneg (m:ℝ))]
  have Ppos : 0<((17^a:ℕ):ℝ) := by positivity
  have logB : Real.log ((17^a:ℕ):ℝ) ≤ 1024*m := by
    simp only [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<17))
      (Nat.cast_nonneg (α:=ℝ) a)
    dsimp [a] at *
    push_cast at *
    linarith
  have poly : 4*(m+1)^2 ≤ C := by
    have h₁ := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=m)) 2
    have h₂ : 2^(m*2) ≤ 2^(8*m) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [C]
    rw [pow_add]
    rw [← pow_mul] at h₁
    nlinarith
  have logsmall : Real.log (((17^a:ℕ):ℝ)*p) < C := by
    rw [Real.log_mul Ppos.ne' ppos.ne']
    have hpoly : 4*((m:ℝ)+1)^2≤C := by exact_mod_cast poly
    nlinarith [mul_nonneg (sub_nonneg.mpr hmR) (Nat.cast_nonneg (α:=ℝ) m)]
  have budget : ((17^a:ℕ):ℝ)*p*Real.exp (-(((3^a:ℕ):ℝ)*S.card/(32*p))) < 1 := by
    rw [Real.exp_neg,←div_eq_mul_inv,div_lt_one (Real.exp_pos _)]
    apply (Real.log_lt_log_iff (by positivity) (Real.exp_pos _)).mp
    rw [Real.log_exp]
    exact logsmall.trans_le rate
  obtain ⟨T,hT,_,rich⟩ := Erdos142Digits17.digit_power a
  obtain ⟨U,hU,counts⟩ := cyclic_step cop T hT S hS hs (3^a:ℕ) (by positivity)
    (fun e => by exact_mod_cast rich e) budget
  have pbig : 2≤p := hp.two_le
  have bbig : 2≤17^a*p := by
    have := Nat.mul_le_mul_right p (Nat.one_le_pow a 17 (by decide))
    omega
  refine ⟨17^a*p,p,bbig,pbig,U,hU,(fun h => by exact_mod_cast output.trans (counts h)),?_⟩
  have logpbig : 0<Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast (show 1<p by omega))
  apply (div_le_iff₀ logpbig).mpr
  rw [Nat.cast_mul,Real.log_mul Ppos.ne' ppos.ne']
  have lower : (m:ℝ)^2/2 ≤ Real.log p := by
    have hn := Real.log_le_log Npos (show (N:ℝ)≤p by exact_mod_cast (show N≤p by omega))
    rw [logN] at hn
    nlinarith [mul_le_mul_of_nonneg_left log_two_range.1 (sq_nonneg (m:ℝ))]
  nlinarith [mul_le_mul_of_nonneg_left lower hη.le,
    mul_le_mul_of_nonneg_right wide (Nat.cast_nonneg (α:=ℝ) m)]

end Erdos142GoodAlphabet

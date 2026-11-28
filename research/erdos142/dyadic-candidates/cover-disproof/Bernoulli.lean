import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

open Finset
open scoped BigOperators
namespace Erdos142Bernoulli

private def weight (u s : Finset ℕ) (p : ℝ) : ℝ :=
  p ^ s.card * (1 - p) ^ (u \ s).card

private def mean (u : Finset ℕ) (p : ℝ) (f : Finset ℕ → ℝ) : ℝ :=
  ∑ s ∈ u.powerset, weight u s p * f s

private theorem mean_congr {u : Finset ℕ} {p : ℝ} {f g : Finset ℕ → ℝ}
    (h : ∀ s ∈ u.powerset, f s = g s) : mean u p f = mean u p g := by
  unfold mean
  exact sum_congr rfl fun s hs => congrArg (weight u s p * ·) (h s hs)

private theorem mean_product (u : Finset ℕ) (p : ℝ) (a b : ℕ → ℝ) :
    mean u p (fun s => (∏ i ∈ s, a i) * ∏ i ∈ u \ s, b i) =
      ∏ i ∈ u, (p * a i + (1-p) * b i) := by
  rw [Finset.prod_add]
  unfold mean
  refine sum_congr rfl fun s _ => ?_
  simp only [weight, prod_mul_distrib, prod_const]
  ring

private theorem mean_one (u : Finset ℕ) (p : ℝ) : mean u p (fun _ => 1) = 1 := by
  simpa using mean_product u p (fun _ => 1) (fun _ => 1)

private theorem off_indicator (u s e : Finset ℕ) (he : e ⊆ u) :
    (∏ i ∈ u \ s, (if i ∈ e then (0:ℝ) else 1)) = if e ⊆ s then 1 else 0 := by
  by_cases h : e ⊆ s
  · rw [if_pos h]
    exact prod_eq_one fun i hi => if_neg fun hmem => (mem_sdiff.mp hi).2 (h hmem)
  · rw [if_neg h]
    obtain ⟨i, hi, hs⟩ := Finset.not_subset.mp h
    exact prod_eq_zero (mem_sdiff.mpr ⟨he hi, hs⟩) (if_pos hi)

private theorem mean_contains {u e : Finset ℕ} (p : ℝ) (he : e ⊆ u) :
    mean u p (fun s => if e ⊆ s then 1 else 0) = p ^ e.card := by
  calc
    _ = mean u p (fun s => (∏ _i ∈ s, (1:ℝ)) * ∏ i ∈ u \ s, if i ∈ e then 0 else 1) :=
      mean_congr fun s _ => by simp [off_indicator u s e he]
    _ = _ := mean_product _ _ _ _
    _ = ∏ i ∈ u, (if i ∈ e then p else 1) := by
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ e <;> simp [hi]
    _ = _ := by rw [Finset.prod_ite_mem]; simp [inter_eq_right.mpr he]

private theorem mean_inter_mgf {u c : Finset ℕ} (p : ℝ) (hc : c ⊆ u) :
    mean u p (fun s => (2:ℝ) ^ (s ∩ c).card) = (1+p)^c.card := by
  calc
    _ = mean u p (fun s => (∏ i ∈ s, (if i ∈ c then (2:ℝ) else 1)) * ∏ _i ∈ u \ s, 1) :=
      mean_congr fun s _ => by rw [Finset.prod_ite_mem]; simp
    _ = _ := mean_product _ _ _ _
    _ = ∏ i ∈ u, (if i ∈ c then 1+p else 1) := by
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ c <;> simp [hi] ; ring
    _ = _ := by rw [Finset.prod_ite_mem]; simp [inter_eq_right.mpr hc]


private theorem mean_sum {ι : Type*} (u : Finset ℕ) (p : ℝ) (J : Finset ι)
    (f : ι → Finset ℕ → ℝ) : mean u p (fun s => ∑ i ∈ J, f i s) =
    ∑ i ∈ J, mean u p (f i) := by
  simp only [mean, mul_sum]
  rw [sum_comm]

private theorem mean_const_mul (u : Finset ℕ) (p c : ℝ) (f : Finset ℕ → ℝ) :
    mean u p (fun s => c * f s) = c * mean u p f := by
  simp only [mean, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private theorem mean_const (u : Finset ℕ) (p c : ℝ) : mean u p (fun _ => c) = c := by
  simpa [mean_one] using mean_const_mul u p c (fun _ => 1)

private theorem mean_sub (u : Finset ℕ) (p : ℝ) (f g : Finset ℕ → ℝ) :
    mean u p (fun s => f s - g s) = mean u p f - mean u p g := by
  simp [mean, mul_sub, sum_sub_distrib]

private theorem mean_card (u : Finset ℕ) (p : ℝ) :
    mean u p (fun s => (s.card : ℝ)) = (u.card:ℝ)*p := by
  calc
    _ = mean u p (fun s => ∑ i ∈ u, if ({i} : Finset ℕ) ⊆ s then (1:ℝ) else 0) :=
      mean_congr fun s hs => by
        simp [singleton_subset_iff, inter_eq_right.mpr (mem_powerset.mp hs)]
    _ = _ := mean_sum _ _ _ _
    _ = ∑ _i ∈ u, p := by
      apply sum_congr rfl
      intro i hi
      simpa using mean_contains p (singleton_subset_iff.mpr hi)
    _ = _ := by simp

private theorem mean_bad (u : Finset ℕ) (p : ℝ) (E : Finset (Finset ℕ))
    (hE : ∀ e ∈ E, e ⊆ u ∧ e.card=4) :
    mean u p (fun s => ((E.filter (· ⊆ s)).card : ℝ)) = (E.card:ℝ)*p^4 := by
  calc
    _ = mean u p (fun s => ∑ e ∈ E, if e ⊆ s then (1:ℝ) else 0) :=
      mean_congr fun s _ => by simp
    _ = _ := mean_sum _ _ _ _
    _ = ∑ _e ∈ E, p^4 := by
      apply sum_congr rfl
      intro e he
      simpa [(hE e he).2] using mean_contains p (hE e he).1
    _ = _ := by simp

private theorem realize {u : Finset ℕ} {p z : ℝ} (hp : 0≤p) (hp' : p≤1)
    (f : Finset ℕ → ℝ) (h : z < mean u p f) : ∃ s ∈ u.powerset, z < f s := by
  by_contra! hn
  have hle : mean u p f ≤ mean u p (fun _ => z) := by
    apply sum_le_sum
    intro s hs
    apply mul_le_mul_of_nonneg_left (hn s hs)
    unfold weight
    positivity
  rw [mean_const] at hle
  linarith

private theorem remove_bad (s : Finset ℕ) (E : Finset (Finset ℕ))
    (hne : ∀ e ∈ E, e.Nonempty) :
    ∃ x ⊆ s, s.card ≤ x.card+(E.filter (· ⊆ s)).card ∧ ∀ e ∈ E, ¬ e ⊆ x := by
  classical
  let pick (e : Finset ℕ) := if h : e.Nonempty then e.min' h else 0
  let bad := E.filter (· ⊆ s)
  let holes := bad.image pick
  refine ⟨s \ holes, sdiff_subset, ?_, ?_⟩
  · exact (card_le_card_sdiff_add_card (s:=s) (t:=holes)).trans
      (Nat.add_le_add_left (card_image_le : holes.card ≤ bad.card) _)
  · intro e he eh
    have h₁ : e ⊆ s := eh.trans sdiff_subset
    have h₂ : pick e ∈ e := by simpa [pick,hne e he] using e.min'_mem (hne e he)
    have h₃ : pick e ∈ holes := mem_image_of_mem _ (mem_filter.mpr ⟨he,h₁⟩)
    exact (mem_sdiff.mp (eh h₂)).2 h₃

private theorem sample_edges (u : Finset ℕ) (E Cs : Finset (Finset ℕ))
    (p A t L : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hL : 0 ≤ L)
    (hE : ∀ e ∈ E, e ⊆ u ∧ e.card = 4)
    (hC : ∀ c ∈ Cs, c ⊆ u ∧ (c.card : ℝ) ≤ A)
    (hb : L + (E.card : ℝ)*p^4 + (u.card:ℝ)*Cs.card*Real.exp (p*A-t*Real.log 2)
        < p*u.card) :
    ∃ x ⊆ u, L < (x.card:ℝ) ∧ (∀ e ∈ E, ¬ e ⊆ x) ∧
      ∀ c ∈ Cs, ((x ∩ c).card:ℝ) < t := by
  classical
  let cst : ℝ := (u.card:ℝ) * Real.exp (-(t*Real.log 2))
  let mg (c s : Finset ℕ) := (2:ℝ)^(s∩c).card
  let pen (s : Finset ℕ) := cst * ∑ c ∈ Cs, mg c s
  let score (s : Finset ℕ) := (s.card:ℝ) - (E.filter (· ⊆ s)).card - pen s
  have hmg : ∀ c ∈ Cs, mean u p (mg c) ≤ Real.exp (p*A) := by
    intro c hc
    rw [show mean u p (mg c) = (1+p)^c.card from mean_inter_mgf _ (hC c hc).1]
    calc
      _ ≤ (Real.exp p)^c.card := by
        apply pow_le_pow_left₀ (by positivity)
        linarith [Real.add_one_le_exp p]
      _ = Real.exp ((c.card:ℝ)*p) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [(hC c hc).2])
  have hcst : 0 ≤ cst := by dsimp [cst]; positivity
  have hpen : mean u p pen ≤ (u.card:ℝ)*Cs.card*Real.exp (p*A-t*Real.log 2) := by
    change mean u p (fun s => cst * ∑ c ∈ Cs, mg c s) ≤ _
    rw [mean_const_mul, mean_sum]
    calc
      _ ≤ cst * ∑ _c ∈ Cs, Real.exp (p*A) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hmg) hcst
      _ = _ := by
        simp only [sum_const, nsmul_eq_mul, cst]
        rw [show p*A-t*Real.log 2 = -(t*Real.log 2) + p*A by ring,Real.exp_add]
        ring
  have hsco : L < mean u p score := by
    change L < mean u p (fun s => (s.card:ℝ) - (E.filter (· ⊆ s)).card - pen s)
    rw [mean_sub,mean_sub,mean_card,mean_bad _ _ _ hE]
    linarith
  obtain ⟨s,hs,hscore⟩ := realize hp hp' score hsco
  have hsu := Finset.mem_powerset.mp hs
  change L < (s.card:ℝ) - (E.filter (· ⊆ s)).card - pen s at hscore
  have hsm (c : Finset ℕ) : 0 ≤ mg c s := by dsimp [mg]; positivity
  have hpenpos : 0 ≤ pen s := mul_nonneg hcst (sum_nonneg fun c _ => hsm c)
  have hall : ∀ c ∈ Cs, ((s∩c).card:ℝ) < t := by
    intro c hc
    by_contra! hn
    have hpow : (2:ℝ)^(s∩c).card = Real.exp (((s∩c).card:ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
    have hfactor : 1 ≤ Real.exp (-(t*Real.log 2)) * mg c s := by
      dsimp [mg]
      rw [hpow,← Real.exp_add,Real.one_le_exp_iff]
      nlinarith [Real.log_pos (by norm_num : (1:ℝ)<2)]
    have hsum := single_le_sum (f:=fun c => mg c s) (fun c _ => hsm c) hc
    have hfrac : (u.card:ℝ) ≤ cst * mg c s := by
      dsimp [cst]
      rw [mul_assoc]
      simpa using mul_le_mul_of_nonneg_left hfactor (by positivity : 0 ≤ (u.card:ℝ))
    have hpu : (u.card:ℝ) ≤ pen s := hfrac.trans (mul_le_mul_of_nonneg_left hsum hcst)
    have hsc : (s.card:ℝ) ≤ u.card := by exact_mod_cast card_le_card hsu
    have hz : 0 ≤ ((E.filter (· ⊆ s)).card:ℝ) := by positivity
    linarith
  obtain ⟨x,hxs,hxc,hex⟩ := remove_bad s E fun e he =>
    card_pos.mp (by rw [(hE e he).2]; decide)
  refine ⟨x,hxs.trans hsu,?_,hex,?_⟩
  · have h₁ : (s.card:ℝ) ≤ (x.card:ℝ)+(E.filter (· ⊆ s)).card := by exact_mod_cast hxc
    linarith
  · intro c hc
    have hcard : (x∩c).card ≤ (s∩c).card :=
      card_le_card (inter_subset_inter hxs (Subset.rfl))
    exact lt_of_le_of_lt (by exact_mod_cast hcard) (hall c hc)

theorem sample_four (N : ℕ) (Cs : Finset (Finset ℕ)) (p A t L : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hL : 0 ≤ L)
    (hC : ∀ c ∈ Cs, c ⊆ Finset.Icc 1 N ∧ (c.card:ℝ) ≤ A)
    (hbudget : L + (N:ℝ)^2*p^4 + (N:ℝ)*(Cs.card:ℝ)*Real.exp (p*A-t*Real.log 2)
      < p*N) :
    ∃ x ⊆ Finset.Icc 1 N, L < (x.card:ℝ) ∧
      (∀ a d : ℕ, 0 < d → ¬ ({a,a+d,a+2*d,a+3*d} : Finset ℕ) ⊆ x) ∧
      ∀ c ∈ Cs, ((x∩c).card:ℝ) < t := by
  classical
  let u := Finset.Icc 1 N
  let pairs := (u ×ˢ u).filter (fun q : ℕ × ℕ => q.1+3*q.2 ≤ N)
  let edge (q : ℕ × ℕ) : Finset ℕ := {q.1,q.1+q.2,q.1+2*q.2,q.1+3*q.2}
  let E := pairs.image edge
  have hU : u.card = N := by simp [u]
  have hEc : E.card ≤ N^2 := calc
    _ ≤ pairs.card := card_image_le
    _ ≤ (u ×ˢ u).card := card_filter_le _ _
    _ = _ := by rw [card_product,hU,pow_two]
  have hE : ∀ e ∈ E, e ⊆ u ∧ e.card=4 := by
    intro e he
    obtain ⟨⟨a,d⟩,hq,rfl⟩ := mem_image.mp he
    obtain ⟨hpair,hend⟩ := mem_filter.mp hq
    obtain ⟨ha,hd⟩ := mem_product.mp hpair
    have ha' := (mem_Icc.mp ha).1
    have hd' := (mem_Icc.mp hd).1
    change a+3*d ≤ N at hend
    constructor
    · intro z hz
      simp only [edge,mem_insert,mem_singleton] at hz
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · change ({a,a+d,a+2*d,a+3*d} : Finset ℕ).card=4
      rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
        card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
        card_insert_of_notMem (by simp only [mem_singleton]; omega),card_singleton]
  have hb : L + (E.card:ℝ)*p^4 + (u.card:ℝ)*Cs.card*Real.exp (p*A-t*Real.log 2) < p*u.card := by
    rw [hU]
    have hcast : (E.card:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast hEc
    linarith [mul_le_mul_of_nonneg_right hcast (by positivity : 0 ≤ p^4)]
  obtain ⟨x,hx,hLx,hfree,hcell⟩ := sample_edges u E Cs p A t L hp hp' hL hE hC hb
  refine ⟨x,hx,hLx,?_,hcell⟩
  intro a d hd hh
  have ha : a ∈ u := hx (hh (by simp))
  have he : a+3*d ∈ u := hx (hh (by simp))
  have hend := (mem_Icc.mp he).2
  have hpair : (a,d) ∈ pairs :=
    mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_Icc.mpr ⟨by omega,by omega⟩⟩,hend⟩
  exact hfree _ (mem_image_of_mem edge hpair) hh

end Erdos142Bernoulli

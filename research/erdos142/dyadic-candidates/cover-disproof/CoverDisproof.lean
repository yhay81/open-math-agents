import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1
import Mathlib

/-! Disproof of the dense square-root covering step for Erdős 142.
The sparse-seed and padding argument is due to @cristian-frunze, event
note 229503. The dependency credits and copyright notices accompany
the relevant subarguments. The final theorem negates the actual step
in the parent module. -/
-- uses note #229503

/- Roth iteration and extremal padding -/


/- The scale recurrence proposed in @cristian-frunze's event note 229503
contradicts Roth and Behrend. The rounding is included in the theorem. -/
namespace Erdos142CoverBootstrap
open Filter Real

def next (j : ℕ) := (7*j+1)/2

theorem square_defect (D : ℕ → ℝ)
    (unbounded : ∀ B : ℝ, ∀ K : ℕ, ∃ j ≥ K, B < D j)
    (upper : ∀ j, D j ≤ 4 * √((j:ℝ)*log 2))
    (cost : ℝ) (K : ℕ) : ∃ j ≥ K, cost < 2*D j-D (next j) := by
  by_contra! bad
  let B := max cost 0
  obtain ⟨j,hj,hD⟩ := unbounded (B+1) (max K 2)
  have hjK := (le_max_left K 2).trans hj
  have hj2 := (le_max_right K 2).trans hj
  let a : ℕ → ℕ := fun n => next^[n] j
  have start : a 0 = j := rfl
  have step (n : ℕ) : a (n+1) = next (a n) := Function.iterate_succ_apply' .. 
  have grow (n : ℕ) : j ≤ a n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [step]; unfold next; omega
  have cap (n : ℕ) : (a n : ℝ) ≤ (15/4:ℝ)^n*j := by
    induction n with
    | zero => simp [start]
    | succ n ih =>
      have hi := grow n
      have he : 4*a (n+1) ≤ 15*a n := by rw [step]; unfold next; omega
      have he' : 4*(a (n+1):ℝ) ≤ 15*a n := by exact_mod_cast he
      rw [pow_succ]
      linarith
  have gain (n : ℕ) : (2:ℝ)^n ≤ D (a n)-B := by
    induction n with
    | zero => rw [start,pow_zero]; linarith
    | succ n ih =>
      have bound := (bad _ (hjK.trans (grow n))).trans (le_max_left cost 0)
      change 2*D (a n)-D (next (a n)) ≤ B at bound
      rw [step,pow_succ]
      linarith
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (16*(j:ℝ)*log 2) (by norm_num : 1 < ((4:ℝ)/(15/4)))
  rw [div_pow,lt_div_iff₀ (by positivity)] at hn
  have hB : 0 ≤ B := le_max_right _ _
  have hpow : (2:ℝ)^n ≤ 4*√((a n:ℝ)*log 2) := (gain n).trans (by linarith [upper (a n)])
  have hs := pow_le_pow_left₀ (by positivity) hpow 2
  rw [mul_pow,Real.sq_sqrt (by positivity),←pow_mul, Nat.mul_comm, pow_mul] at hs
  have hc := mul_le_mul_of_nonneg_right (cap n) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  norm_num at hs
  nlinarith

noncomputable def rho (j : ℕ) : ℝ := (rothNumberNat (2^j) : ℝ) / (2:ℝ)^j

/-- No fixed constant bounds the density at the longer scale by the square
of the density at the shorter scale. -/
theorem density_gain (C : ℝ) (hC : 0<C) (K : ℕ) :
    ∃ j ≥ K, C*(rho j)^2 < rho (next j) := by
  let p (j : ℕ) : ℝ := (2:ℝ)^j
  let v (j : ℕ) : ℝ := rothNumberNat (2^j)
  let D (j : ℕ) := log (p j)-log (v j)
  have hp (j : ℕ) : 0<p j := by dsimp [p]; positivity
  have hb (j : ℕ) : p j * exp (-4 * √(log (p j))) ≤ v j := by
    simpa [p,v] using Behrend.roth_lower_bound (N := 2^j)
  have hv (j : ℕ) := (mul_pos (hp j) (exp_pos _)).trans_le (hb j)
  have hD (j : ℕ) : D j ≤ 4 * √((j:ℝ)*log 2) := by
    have h := log_le_log (mul_pos (hp j) (exp_pos _)) (hb j)
    rw [log_mul (hp j).ne' (exp_pos _).ne',log_exp] at h
    have he : log (p j) = j * log 2 := log_pow _ _
    dsimp only [D]
    rw [he] at h ⊢
    linarith
  have hun (B : ℝ) (M : ℕ) : ∃ j ≥ M, B < D j := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (rothNumberNat_isLittleO_id.def (exp_pos (-(B+1))))
    let j := max M N
    have hj : N ≤ 2^j := (le_max_right M N).trans Nat.lt_two_pow_self.le
    have hle : v j ≤ exp (-(B+1))*p j := by simpa [p,v,Real.norm_eq_abs] using hN _ hj
    have h := log_le_log (hv j) hle
    rw [log_mul (exp_pos _).ne' (hp j).ne',log_exp] at h
    exact ⟨j,le_max_left _ _, by dsimp [D]; linarith⟩
  obtain ⟨j,hj,h⟩ := square_defect D hun hD (log C) K
  have pos (i : ℕ) : 0 < rho i := div_pos (hv i) (hp i)
  have hl (i : ℕ) : log (rho i) = -D i := by
    change log (v i / p i) = -(log (p i)-log (v i))
    rw [log_div (hv i).ne' (hp i).ne']; ring
  refine ⟨j,hj,(log_lt_log_iff (mul_pos hC (sq_pos_of_pos (pos j))) (pos _)).mp ?_⟩
  rw [log_mul hC.ne' (sq_pos_of_pos (pos j)).ne',log_pow,hl,hl]
  norm_num at *
  linarith

end Erdos142CoverBootstrap


/- Padding construction of Mapika and Claude Fable 5.2, upstream commit
0a66be4cf995cad57f9a340baacd789d8d2f0d5c, with the proposition expanded. -/
namespace Erdos142CoverPadding

open Erdos142 Filter Real

lemma roth_le_r (L : ℕ) : rothNumberNat L ≤ r 4 L := by
  obtain ⟨t, ht, hcard, hfree⟩ := rothNumberNat_spec L
  have hS : t.image (· + 1) ⊆ Finset.Icc 1 L := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp (ht hy)
    simp only [Finset.mem_Icc]; omega
  have hSc : (t.image (· + 1)).card = t.card :=
    Finset.card_image_of_injective _ (add_left_injective 1)
  have hfS : ((t.image (· + 1) : Finset ℕ) : Set ℕ).IsAPOfLengthFree ((4 : ℕ) : ℕ∞) := by
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by norm_num)
    rintro ⟨a, d, hd, hmem⟩
    have h0 := hmem 0 (by norm_num)
    have h1 := hmem 1 (by norm_num)
    have h2 := hmem 2 (by norm_num)
    simp only [Finset.mem_image] at h0 h1 h2
    obtain ⟨x0, hx0, e0⟩ := h0
    obtain ⟨x1, hx1, e1⟩ := h1
    obtain ⟨x2, hx2, e2⟩ := h2
    have := threeAPFree_iff_eq_right.mp hfree (Finset.mem_coe.mpr hx0)
      (Finset.mem_coe.mpr hx1) (Finset.mem_coe.mpr hx2) (by omega)
    omega
  have := OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard hS hfS
  rw [← hcard, ← hSc]; exact this

lemma eventually_sq : ∀ᶠ L : ℕ in atTop, 4 * L < (rothNumberNat L) ^ 2 := by
  rw [Filter.eventually_atTop]
  refine ⟨⌈exp 81⌉₊, fun L hL => ?_⟩
  have hL' : exp 81 ≤ (L : ℝ) := Nat.ceil_le.mp hL
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (exp_pos _) hL'
  have hlog : 81 ≤ log L := by
    rw [← log_exp 81]; exact log_le_log (exp_pos _) hL'
  have hs : 9 ≤ √(log L) := by
    rw [show (9 : ℝ) = √81 by
      rw [show (81 : ℝ) = 9 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt hlog
  have hss : √(log L) ^ 2 = log L := sq_sqrt (by linarith)
  have hB := Behrend.roth_lower_bound (N := L)
  have hexp : 4 < exp (log L - 8 * √(log L)) := by
    have h1 : log L - 8 * √(log L) ≥ 9 := by nlinarith
    have h2 := add_one_le_exp (log L - 8 * √(log L))
    linarith
  have e1 : exp (log L - 8 * √(log L)) =
      (L : ℝ) * exp (-4 * √(log L)) * exp (-4 * √(log L)) := by
    rw [show log L - 8 * √(log L) = log L + (-4 * √(log L)) + (-4 * √(log L)) by ring,
      exp_add, exp_add, exp_log hLpos]
  have hm0 : 0 ≤ (L : ℝ) * exp (-4 * √(log L)) := by positivity
  have hR : ((L : ℝ) * exp (-4 * √(log L))) ^ 2 ≤ (rothNumberNat L : ℝ) ^ 2 :=
    pow_le_pow_left₀ hm0 hB 2
  have hfin : (4 * L : ℝ) < (rothNumberNat L : ℝ) ^ 2 := by
    have : ((L : ℝ) * exp (-4 * √(log L))) ^ 2 = L * exp (log L - 8 * √(log L)) := by
      rw [e1]; ring
    nlinarith
  exact_mod_cast hfin

lemma free_union (L : ℕ) (X E : Finset ℕ) (hX : X ⊆ Finset.Icc 1 L)
    (hE : E ⊆ Finset.Icc 1 L)
    (hXf : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ X)
    (hEf : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ E) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ X ∪ E.image (· + 3 * L) := by
  rintro ⟨a, d, hd, hmem⟩
  have key : ∀ i < 4, (a + i * d ∈ X ∧ a + i * d ≤ L) ∨
      (a + i * d - 3 * L ∈ E ∧ 3 * L < a + i * d ∧ a + i * d ≤ 4 * L) := by
    intro i hi
    rcases Finset.mem_union.mp (hmem i hi) with h | h
    · left; exact ⟨h, (Finset.mem_Icc.mp (hX h)).2⟩
    · right
      obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp h
      have := Finset.mem_Icc.mp (hE hy)
      refine ⟨?_, ?_, ?_⟩
      · rw [← hye, Nat.add_sub_cancel]; exact hy
      · omega
      · omega
  have hle : ∀ i < 4, i * d ≤ 3 * d := fun i hi => Nat.mul_le_mul_right d (by omega)
  have k0 := key 0 (by norm_num)
  have k1 := key 1 (by norm_num)
  have k2 := key 2 (by norm_num)
  have k3 := key 3 (by norm_num)
  simp only [zero_mul, add_zero, one_mul] at k0 k1
  by_cases hA : a + 3 * d ≤ L
  · exact hXf ⟨a, d, hd, fun i hi =>
      ((key i hi).resolve_right (by have := hle i hi; omega)).1⟩
  by_cases hB : 3 * L < a
  · refine hEf ⟨a - 3 * L, d, hd, fun i hi => ?_⟩
    have h := ((key i hi).resolve_left (by have := Nat.zero_le (i * d); omega)).1
    have e : a - 3 * L + i * d = a + i * d - 3 * L := by omega
    rw [e]; exact h
  · exfalso
    omega

end Erdos142CoverPadding

namespace Erdos142CoverPadding
open Erdos142 Filter Real

theorem pad :
    ∀ᶠ L : ℕ in atTop, ∀ X : Finset ℕ, X ⊆ Finset.Icc 1 L →
    (X : Set ℕ).IsAPOfLengthFree 4 →
    ∃ Z : Finset ℕ, X ⊆ Z ∧ Z ⊆ Finset.Icc 1 (4*L) ∧
      (Z : Set ℕ).IsAPOfLengthFree 4 ∧ r 4 L + X.card ≤ Z.card ∧ 4*L < Z.card^2 := by
  filter_upwards [Erdos142CoverPadding.eventually_sq] with L hL
  intro X hX hXf
  obtain ⟨E, hE, hEf, hEc⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2.extremizer (k := 4) (by norm_num) L
  have hXf' : (X : Set ℕ).IsAPOfLengthFree ((4 : ℕ) : ℕ∞) := by exact_mod_cast hXf
  have hdisj : Disjoint X (E.image (· + 3 * L)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    have h1 := Finset.mem_Icc.mp (hX hx)
    have h2 := Finset.mem_Icc.mp (hE hy)
    omega
  have hcard : (X ∪ E.image (· + 3 * L)).card = X.card + Erdos142.r 4 L := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (add_left_injective (3 * L)), hEc]
  have hfree : ((X ∪ E.image (· + 3 * L) : Finset ℕ) : Set ℕ).IsAPOfLengthFree ((4 : ℕ) : ℕ∞) :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by norm_num)
      (Erdos142CoverPadding.free_union L X E hX hE
        (OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step (by norm_num) hXf')
        (OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step (by norm_num) hEf))
  refine ⟨X ∪ E.image (· + 3 * L), Finset.subset_union_left, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · have := Finset.mem_Icc.mp (hX h)
      simp only [Finset.mem_Icc]; omega
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      have := Finset.mem_Icc.mp (hE hy)
      simp only [Finset.mem_Icc]; omega
  · exact_mod_cast hfree
  · omega
  · have h1 := Erdos142CoverPadding.roth_le_r L
    have h2 : rothNumberNat L ≤ (X ∪ E.image (· + 3 * L)).card := by omega
    calc 4 * L < (rothNumberNat L) ^ 2 := hL
      _ ≤ _ := Nat.pow_le_pow_left h2 2

end Erdos142CoverPadding


/- If the sparse-seed statement holds then the leaf's covering assertion is false.
The argument is due to @cristian-frunze, event note 229503. -/
namespace Erdos142CoverConsequence
open Finset Erdos142 Filter Erdos142CoverBootstrap Erdos142CoverPadding
open OMA.R_Erdos142_erdos_142_variants_lower_R2

theorem three_le_roth (N : ℕ) : r 3 N ≤ rothNumberNat N := by
  classical
  obtain ⟨S,hs,hf,hc⟩ := extremizer (k := 3) (by decide) N
  have forbid {x y z : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hlt : x < y)
      (he : x + z = y + y) : False := by
    apply no_positive_step (k := 3) (by decide) hf
    refine ⟨x, y - x, by omega, fun i hi => ?_⟩
    change x + i * (y - x) ∈ S
    interval_cases i
    · simpa using hx
    · simpa only [one_mul, show x + (y - x) = y by omega] using hy
    · simpa only [show x + 2 * (y - x) = z by omega] using hz
  have h3 : ThreeAPFree (S : Set ℕ) := by
    intro x hx y hy z hz he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hr
    · exact forbid hx hy hz hl he
    · exact forbid hz hy hx (by omega) (by omega)
  have H := h3.le_addRothNumber hs
  have hsets : Icc 1 N = Ico 1 (N + 1) := by ext x; simp
  rw [hsets, addRothNumber_Ico] at H
  simpa [hc] using H

/-- Inside a four-free seed every three-free subset takes at most a fixed
multiple of the smaller-scale Roth density. -/
def Seed : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ᶠ j : ℕ in atTop,
    let M : ℕ := 2^j
    let N : ℕ := 2^((7*j+1)/2)
    ∃ X : Finset ℕ, X ⊆ Icc 1 N ∧ (X : Set ℕ).IsAPOfLengthFree 4 ∧ 0<X.card ∧
      ∀ B : Finset ℕ, B ⊆ X → (B : Set ℕ).IsAPOfLengthFree 3 →
        (B.card:ℝ) ≤ C*((r 3 M:ℝ)/M)*X.card

theorem palette_lower {X : Finset ℕ} {q : ℕ} (hx : 0<X.card) {u : ℝ}
    (small : ∀ B : Finset ℕ, B ⊆ X → (B : Set ℕ).IsAPOfLengthFree 3 → (B.card:ℝ) ≤ u*X.card)
    (P : Fin q → Finset ℕ) (cover : X ⊆ univ.biUnion P)
    (free : ∀ i, ((P i:Finset ℕ):Set ℕ).IsAPOfLengthFree 3) : 1 ≤ q*u := by
  classical
  let Q (i:Fin q) := X ∩ P i
  have sub : X ⊆ univ.biUnion Q := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (cover hx)
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_inter.mpr ⟨hx,hi⟩⟩
  have each (i:Fin q) : ((Q i).card:ℝ) ≤ u*X.card := by
    apply small _ inter_subset_left
    intro Y hy hp
    exact free i Y (fun y h => (mem_inter.mp (hy h)).2) hp
  have total := (card_le_card sub).trans (card_biUnion_le ..)
  have totalR : (X.card:ℝ) ≤ ∑ i:Fin q, ((Q i).card:ℝ) := by exact_mod_cast total
  have cap := sum_le_sum fun i (_ : i ∈ (univ:Finset (Fin q))) => each i
  have H : (X.card:ℝ) ≤ (q*u)*(X.card:ℝ) := by
    simpa [mul_assoc] using totalR.trans cap
  have pos : (0:ℝ) < X.card := by exact_mod_cast hx
  exact (mul_le_mul_iff_left₀ pos).mp (by simpa using H : 1*(X.card:ℝ) ≤ _)

theorem disproof_of_seed (seed : Seed) :
    ¬ OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1.H1 := by
  rintro ⟨D,hD,covers⟩
  obtain ⟨C,hC,seeds⟩ := seed
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp seeds
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp pad
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp covers
  let cost := 4*D^3*C^2
  have Dpos : 0<D := by linarith
  obtain ⟨j,hj,hgain⟩ := density_gain cost (by dsimp [cost]; positivity) (max j₀ (max L₀ N₀))
  let M : ℕ := 2^j
  let N : ℕ := 2^(next j)
  have hjN : j ≤ N := (show j ≤ next j by unfold next; omega).trans Nat.lt_two_pow_self.le
  have hl := (le_max_right j₀ (max L₀ N₀)).trans (hj.trans hjN)
  obtain ⟨X,hX,hfree,hx,small⟩ := hj₀ j ((le_max_left ..).trans hj)
  obtain ⟨Z,hXZ,hZ,hZf,hZc,hZs⟩ := hL₀ N ((le_max_left L₀ N₀).trans hl) X hX hfree
  obtain ⟨q,P,cover,free,budget⟩ := hN₀ (4*N) (by have := (le_max_right L₀ N₀).trans hl; omega)
    Z hZ hZf hZs
  have Mn : 0<(M:ℝ) := by dsimp [M]; positivity
  have Nn : 0<(N:ℝ) := by dsimp [N]; positivity
  have rup : (r 3 M:ℝ)/M ≤ rho j := by
    change _ ≤ (rothNumberNat M:ℝ)/(2:ℝ)^j
    have e : (M:ℝ) = (2:ℝ)^j := by simp [M]
    rw [←e]
    exact div_le_div_of_nonneg_right (by exact_mod_cast three_le_roth M) Mn.le
  have lower : 1 ≤ q*(C*rho j) := by
    apply palette_lower hx (P := P) (cover := hXZ.trans cover) (free := fun i => (free i).2)
    intro B bs bf
    exact (small B bs bf).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rup hC.le) (by positivity))
  have rv : (rothNumberNat N:ℝ) ≤ Z.card := by exact_mod_cast (roth_le_r N).trans (by omega)
  have qb : (q:ℝ)^2*(rothNumberNat N:ℝ)/N ≤ 4*D^3 := by
    apply (div_le_iff₀ Nn).mpr
    have H := (mul_le_mul_of_nonneg_left rv (sq_nonneg (q:ℝ))).trans budget
    push_cast at H
    linarith
  have rr : rho (next j) = (rothNumberNat N:ℝ)/N := by simp [rho,N]
  have rpos : 0 ≤ rho (next j) := by rw [rr]; positivity
  have sq : 1 ≤ ((q:ℝ)*(C*rho j))^2 := by nlinarith [sq_nonneg ((q:ℝ)*(C*rho j)-1)]
  have contra : rho (next j) ≤ cost*(rho j)^2 := calc
    _ ≤ ((q:ℝ)*(C*rho j))^2 * rho (next j) := by
      simpa using mul_le_mul_of_nonneg_right sq rpos
    _ = ((q:ℝ)^2*(rothNumberNat N:ℝ)/N)*(C*rho j)^2 := by rw [rr]; ring
    _ ≤ (4*D^3)*(C*rho j)^2 := mul_le_mul_of_nonneg_right qb (sq_nonneg _)
    _ = _ := by dsimp [cost]; ring
  exact (not_lt_of_ge contra) hgain

end Erdos142CoverConsequence


/- Finite sampling -/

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

/- Dyadic parameter estimates -/

/- Numerical estimates and the Bernoulli-to-seed implication for the sparse-cover leaf. -/
/- The interval characterization and upper bound on cardinality are from @mucoucah's
merged lower.R3 reduction. The one-based Roth comparison also appears in RothDefect. -/
namespace Erdos142SparseRoth
open Erdos142 Finset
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

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

theorem roth_le_three (N:ℕ) : rothNumberNat N ≤ r 3 N := by
  classical
  obtain ⟨A, ha, hc, hf⟩ := rothNumberNat_spec N
  let S := A.map (addLeftEmbedding 1)
  have hs : S.card = rothNumberNat N := by simpa [S] using hc
  rw [← hs]
  apply card_le_r
  · rintro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    have hb := mem_range.mp (ha hy)
    change 1 + y ∈ Icc 1 N
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [apFree_iff (by decide : 1 < 3)]
    rintro ⟨x, d, hd, hap⟩
    have term (i : ℕ) (hi : i < 3) : ∃ b ∈ A, 1 + b = x + i * d := mem_map.mp (hap i hi)
    obtain ⟨b, hb, eb⟩ := term 0 (by decide)
    obtain ⟨c, hcc, ec⟩ := term 1 (by decide)
    obtain ⟨z, hz, ez⟩ := term 2 (by decide)
    simp only [zero_mul, one_mul, add_zero] at eb ec
    have he := hf hb hcc hz (by omega)
    omega

end Erdos142SparseRoth

namespace Erdos142SparseParams
open Filter Real
open scoped Topology

lemma eventual_dom (C a b : ℝ) (hab : a < b) :
    ∀ᶠ x : ℝ in atTop, C * x^a ≤ x^b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop C,
    eventually_gt_atTop (0 : ℝ)] with x h hx
  calc
    _ ≤ x^(b-a) * x^a := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx.le _)
    _ = x^b := by rw [← Real.rpow_add hx]; congr 1; ring

lemma eventual_log_le : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x^(1/1000 : ℝ) := by
  filter_upwards [(isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/1000)).bound
    (by norm_num : (0:ℝ)<1), eventually_ge_atTop (1:ℝ)] with x h hx
  have h0 : 0 ≤ x := by linarith
  simpa [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hx),
    abs_of_nonneg (Real.rpow_nonneg h0 _)] using h

lemma eventual_behrend : ∀ᶠ m : ℕ in atTop,
    (m : ℝ)^(-(1/1000 : ℝ)) ≤ (rothNumberNat m : ℝ)/m := by
  obtain ⟨m₀,hm₀⟩ := exists_nat_gt (Real.exp (4000^2))
  filter_upwards [eventually_ge_atTop m₀] with m hm
  have hm' : Real.exp (4000^2) < (m:ℝ) := lt_of_lt_of_le hm₀ (by exact_mod_cast hm)
  have mp : 0 < (m:ℝ) := (Real.exp_pos _).trans hm'
  have hl : (4000:ℝ)^2 < Real.log m := (Real.lt_log_iff_exp_lt mp).mpr hm'
  have hs := Real.sq_sqrt (show 0≤Real.log (m:ℝ) by linarith)
  have hlarge : (4000:ℝ) ≤ Real.sqrt (Real.log m) := by
    nlinarith [Real.sqrt_nonneg (Real.log (m:ℝ))]
  have hab : Real.log m * (-(1/1000:ℝ)) ≤ -4*Real.sqrt (Real.log m) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hlarge) (Real.sqrt_nonneg (Real.log (m:ℝ)))]
  apply (le_div_iff₀ mp).mpr
  rw [Real.rpow_def_of_pos mp]
  calc
    _ ≤ Real.exp (-4*Real.sqrt (Real.log m)) * m := by
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hab) mp.le
    _ ≤ _ := by simpa [mul_comm] using Behrend.roth_lower_bound (N:=m)


lemma prod_rpow (n : ℝ) (hn:0<n) (a b c:ℝ) (h:a+b=c) :
    n^a*n^b=n^c := by rw [←Real.rpow_add hn,h]

lemma entropy_of_card (n c : ℕ) (hn:0<n)
    (hc:c ≤ (4*n+1)^(⌊288*(n:ℝ)^(-(35/100:ℝ))*n⌋₊+1)) :
    (c:ℝ) ≤ Real.exp ((288*(n:ℝ)^(65/100:ℝ)+1)*Real.log (4*(n:ℝ)+1)) := by
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  let z := ⌊288*(n:ℝ)^(-(35/100:ℝ))*n⌋₊+1
  have hu : (c:ℝ) ≤ (4*(n:ℝ)+1)^z := by exact_mod_cast hc
  have hh : (n:ℝ)^(-(35/100:ℝ)) * n = (n:ℝ)^(65/100:ℝ) := by
    simpa using prod_rpow n np (-(35/100)) 1 (65/100) (by norm_num)
  have hz : (z:ℝ) ≤ 288*(n:ℝ)^(65/100:ℝ)+1 := by
    dsimp [z]; push_cast
    rw [←hh,←mul_assoc]
    exact add_le_add (Nat.floor_le (show 0≤288*(n:ℝ)^(-(35/100:ℝ))*(n:ℝ) by positivity)) le_rfl
  calc _ ≤ _ := hu
       _ = Real.exp ((z:ℝ)*Real.log (4*(n:ℝ)+1)) := by
         rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
       _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz (Real.log_nonneg (by linarith)))

/-- The numerical budget for the finite alteration, with real-valued family size. -/
theorem eventual_budget (c K : ℝ) (hc:0≤c) (hK:1≤K) :
    ∀ᶠ n:ℝ in atTop, ∀ (ρ F:ℝ), n^(-(1/1000:ℝ))≤ρ → 0≤F →
      F ≤ Real.exp ((c*n^(65/100:ℝ)+1)*Real.log (4*n+1)) →
      let p:=n^(-(34/100:ℝ))
      let A:=K*n*ρ
      p*n/2 + n^2*p^4 + n*F*Real.exp (p*A-(4*p*A)*Real.log 2) < p*n := by
  let C := (c+1)*(Real.log 5+1)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventual_log_le,
      eventual_dom (4*C) (651/1000) (659/1000) (by norm_num),
      eventual_dom 4 (1/1000) (659/1000) (by norm_num),
      eventual_dom 8 (64/100) (66/100) (by norm_num),
      eventual_dom 8 0 (66/100) (by norm_num)] with n hn hl he hsmall halter hone
  intro ρ F hr hF hcard
  dsimp only
  have np : 0<n := by linarith
  have s1 : 1 ≤ n^(1/1000:ℝ) := Real.one_le_rpow hn (by norm_num)
  have s2 : 1 ≤ n^(65/100:ℝ) := Real.one_le_rpow hn (by norm_num)
  have lg : 0 ≤ Real.log (5:ℝ) := Real.log_nonneg (by norm_num)
  have hlog : Real.log (4*n+1) ≤ (Real.log 5+1)*n^(1/1000:ℝ) := by
    calc _ ≤ Real.log (5*n) := Real.log_le_log (by positivity) (by linarith)
         _ = Real.log 5+Real.log n := Real.log_mul (by norm_num) np.ne'
         _ ≤ _ := by nlinarith [mul_nonneg lg (sub_nonneg.mpr s1)]
  have hpow : n^(65/100:ℝ)*n^(1/1000:ℝ)=n^(651/1000:ℝ) :=
    prod_rpow n np _ _ _ (by norm_num)
  have hentropy : (c*n^(65/100:ℝ)+1)*Real.log (4*n+1) ≤ C*n^(651/1000:ℝ) := by
    calc _ ≤ ((c+1)*n^(65/100:ℝ))*((Real.log 5+1)*n^(1/1000:ℝ)) := by
              apply mul_le_mul (by linarith) hlog (Real.log_nonneg (by linarith)) (by positivity)
         _ = _ := by dsimp [C]; rw [←hpow]; ring
  have pp : 0 < n^(-(34/100:ℝ)) := Real.rpow_pos_of_pos np _
  have rp : 0<ρ := (Real.rpow_pos_of_pos np _).trans_le hr
  have pn : n^(-(34/100:ℝ))*n = n^(66/100:ℝ) := by
    simpa using prod_rpow n np (-(34/100)) 1 (66/100) (by norm_num)
  have s3 : n^(66/100:ℝ)*n^(-(1/1000:ℝ)) = n^(659/1000:ℝ) :=
    prod_rpow n np _ _ _ (by norm_num)
  have mass : n^(659/1000:ℝ) ≤ n^(-(34/100:ℝ))*(K*n*ρ) := calc
    _ = (n^(-(34/100:ℝ))*n)*n^(-(1/1000:ℝ)) := by rw [pn,s3]
    _ ≤ (n^(-(34/100:ℝ))*n)*ρ := mul_le_mul_of_nonneg_left hr (by positivity)
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hK) (show 0≤n^(-(34/100:ℝ))*n*ρ by positivity)]
  have logtwo : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have htot : Real.log n + ((c*n^(65/100:ℝ)+1)*Real.log (4*n+1)) +
      (n^(-(34/100:ℝ))*(K*n*ρ)-(4*n^(-(34/100:ℝ))*(K*n*ρ))*Real.log 2) ≤ 0 := by
    have hmass:0≤n^(-(34/100:ℝ))*(K*n*ρ) := by positivity
    nlinarith [mul_nonneg hmass (sub_nonneg.mpr logtwo)]
  have tail : n*F*Real.exp (n^(-(34/100:ℝ))*(K*n*ρ)-(4*n^(-(34/100:ℝ))*(K*n*ρ))*Real.log 2) ≤ 1 := by
    calc _ ≤ (Real.exp (Real.log n) * Real.exp ((c*n^(65/100:ℝ)+1)*Real.log (4*n+1))) * _ := by
               rw [Real.exp_log np]; gcongr
         _ = Real.exp _ := by rw [←Real.exp_add,←Real.exp_add]
         _ ≤ Real.exp 0 := Real.exp_le_exp.mpr htot
         _ = 1 := Real.exp_zero
  have sq : n^2*(n^(-(34/100:ℝ)))^4=n^(64/100:ℝ) := by
    rw [←Real.rpow_mul_natCast np.le,←Real.rpow_natCast n 2,←Real.rpow_add np]
    norm_num
  rw [sq,pn]
  simp only [Real.rpow_zero,mul_one] at hone
  linarith

end Erdos142SparseParams
namespace Erdos142SparseParams
open Filter Real
open scoped Topology

def smallScale (j:ℕ) : ℕ := 2^j
def largeScale (j:ℕ) : ℕ := 2^((7*j+1)/2)

lemma small_to_large (j:ℕ) : smallScale j ≤ largeScale j := by
  exact Nat.pow_le_pow_right (by decide) (by omega : j≤(7*j+1)/2)

lemma scale_power (j:ℕ) : ((smallScale j:ℕ):ℝ) ≤ (largeScale j:ℝ)^(2/7:ℝ) := by
  have h : smallScale j ^ 7 ≤ largeScale j ^ 2 := by
    unfold smallScale largeScale; rw [←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega : j*7≤((7*j+1)/2)*2)
  have hh : (smallScale j:ℝ)^7 ≤ (largeScale j:ℝ)^2 := by exact_mod_cast h
  have hp : 0≤(smallScale j:ℝ) := by positivity
  have hq : 0≤(largeScale j:ℝ) := by positivity
  have b:=Real.rpow_le_rpow (show 0≤ (smallScale j:ℝ)^7 by positivity) hh
    (by norm_num : (0:ℝ)≤1/7)
  rw [←Real.rpow_natCast_mul hp,←Real.rpow_natCast_mul hq] at b
  norm_num at b ⊢
  exact b

lemma growth_small : Tendsto smallScale atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)

lemma growth_large : Tendsto largeScale atTop atTop := by
  exact tendsto_atTop_mono small_to_large growth_small

lemma density_floor_transfer (j:ℕ) (ρ:ℝ)
    (h : (smallScale j:ℝ)^(-(1/1000:ℝ))≤ρ) :
    (largeScale j:ℝ)^(-(1/1000:ℝ))≤ρ := by
  have hm : 0<(smallScale j:ℝ) := by dsimp [smallScale]; positivity
  exact (Real.rpow_le_rpow_of_nonpos hm (by exact_mod_cast small_to_large j)
    (by norm_num)).trans h

lemma container_error (j:ℕ) (ρ:ℝ)
    (hr:(largeScale j:ℝ)^(-(1/1000:ℝ))≤ρ) :
    (smallScale j:ℝ) / ((largeScale j:ℝ)^(-(35/100:ℝ)))^2 ≤ (largeScale j:ℝ)*ρ := by
  let n : ℝ := largeScale j
  have hn : 1 ≤ n := by dsimp [n,largeScale]; exact_mod_cast (Nat.one_le_pow _ _ (by decide : 0<2))
  have np : 0<n := by linarith
  have hp := scale_power j
  change (smallScale j:ℝ) / (n^(-(35/100:ℝ)))^2 ≤ n*ρ
  calc _ ≤ n^(2/7:ℝ)/(n^(-(35/100:ℝ)))^2 := by
             exact div_le_div_of_nonneg_right hp (by positivity)
       _ = n^((2/7:ℝ)+70/100) := by
             rw [← Real.rpow_mul_natCast np.le,←Real.rpow_sub np]
             congr 1; norm_num
       _ ≤ n^(1-(1/1000:ℝ)) := Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
       _ = n * n^(-(1/1000:ℝ)) := by
             rw [sub_eq_add_neg,Real.rpow_add np,Real.rpow_one]
       _ ≤ _ := mul_le_mul_of_nonneg_left hr np.le

end Erdos142SparseParams
namespace Erdos142SparseParams
open Filter Real Finset
open scoped Topology

lemma eventual_room :
    ∀ᶠ n:ℝ in atTop, n^(-(35/100:ℝ)) ≤ 1/72 ∧
      n < (n^(-(34/100:ℝ))*n/2)^2 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventual_dom 72 0 (35/100) (by norm_num),
    eventual_dom 8 1 (132/100) (by norm_num)] with n hn hτ hr
  simp only [Real.rpow_zero,mul_one,Real.rpow_one] at hτ hr
  constructor
  · rw [Real.rpow_neg hn.le]
    simpa only [one_div] using (inv_le_inv₀ (Real.rpow_pos_of_pos hn (35/100:ℝ)) (by norm_num : (0:ℝ)<72)).mpr hτ
  · have he : n^(-(34/100:ℝ))*n = n^(66/100:ℝ) := by
      simpa using prod_rpow n hn (-(34/100)) 1 (66/100) (by norm_num)
    rw [he,div_pow,←Real.rpow_mul_natCast hn.le]
    norm_num at *
    linarith

/-- Sampling on the fine dyadic interval; all density constants are uniform in the dyadic index. -/
theorem seed_from_containers (ρ:ℕ→ℝ)
    (hρ:∀ᶠ j:ℕ in atTop, (smallScale j:ℝ)^(-(1/1000:ℝ)) ≤ ρ j)
    (b e : ℝ) (hb:0≤b) (he:0≤e) :
    ∀ᶠ j:ℕ in atTop, ∀ (Cs:Finset (Finset ℕ)),
      Cs.card ≤ (4*largeScale j+1)^(⌊288*(largeScale j:ℝ)^(-(35/100:ℝ))*largeScale j⌋₊+1) →
      (∀ C∈Cs, C⊆Icc 1 (largeScale j) ∧ (C.card:ℝ)≤b*(largeScale j:ℝ)*ρ j+
        e*(smallScale j:ℝ)/((largeScale j:ℝ)^(-(35/100:ℝ)))^2) →
      ∃ X ⊆ Icc 1 (largeScale j),
        largeScale j < X.card^2 ∧
        (∀ a d:ℕ, 0<d → ¬ ({a,a+d,a+2*d,a+3*d}:Finset ℕ) ⊆ X) ∧
        (largeScale j:ℝ)^(-(34/100:ℝ))*largeScale j/2 < X.card ∧
        ∀ C∈Cs, ((X∩C).card:ℝ)<8*(b+e+1)*ρ j*X.card := by
  let K:=b+e+1
  have hK:1≤K := by dsimp [K]; linarith
  have grow:Tendsto (fun j:ℕ => (largeScale j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp growth_large
  filter_upwards [hρ,grow.eventually (eventual_budget 288 K (by norm_num) hK),
    grow.eventually eventual_room] with j hfloor budget room
  let n:ℝ:=largeScale j
  let p:=n^(-(34/100:ℝ))
  let A:=K*n*ρ j
  have hnNat:0<largeScale j := by dsimp [largeScale]; positivity
  have hn1:1≤n := by dsimp [n]; exact_mod_cast hnNat
  have hn:0<n := by linarith
  have hp:0<p := Real.rpow_pos_of_pos hn _
  have pp:p≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
  have hroot:=density_floor_transfer j (ρ j) hfloor
  have hr:0<ρ j := (Real.rpow_pos_of_pos hn _).trans_le hroot
  have err:=container_error j (ρ j) hroot
  intro Cs hfamily hC
  have caps (C:Finset ℕ) (h:C∈Cs) : C⊆Icc 1 (largeScale j) ∧ (C.card:ℝ)≤A := by
    refine ⟨(hC C h).1,(hC C h).2.trans ?_⟩
    change b*n*ρ j+ e*(smallScale j:ℝ)/(n^(-(35/100:ℝ)))^2 ≤ K*n*ρ j
    change (smallScale j:ℝ)/(n^(-(35/100:ℝ)))^2≤n*ρ j at err
    rw [mul_div_assoc]
    dsimp [K]; nlinarith [mul_le_mul_of_nonneg_left err he, mul_nonneg hn.le hr.le]
  have num:=budget (ρ j) (Cs.card:ℝ) hroot (by positivity) (entropy_of_card _ _ hnNat hfamily)
  obtain ⟨X,hX,hsize,hfree,hcap⟩:=Erdos142Bernoulli.sample_four (largeScale j) Cs p A
    (4*p*A) (p*n/2) hp.le pp (by positivity) caps num
  refine ⟨X,hX,?_,hfree,hsize,?_⟩
  · have hsq: n < (X.card:ℝ)^2 := lt_trans room.2 (by gcongr)
    change (largeScale j:ℝ)<(X.card:ℝ)^2 at hsq
    exact_mod_cast hsq
  · intro C h
    refine (hcap C h).trans_le ?_
    have hmul := mul_le_mul_of_nonneg_left hsize.le (show 0≤8*K*ρ j by positivity)
    dsimp [A,K] at *; nlinarith

theorem upstream_density_floor :
    ∀ᶠ j:ℕ in atTop, (smallScale j:ℝ)^(-(1/1000:ℝ)) ≤
      (Erdos142.r 3 (smallScale j) : ℝ) / smallScale j := by
  filter_upwards [growth_small.eventually eventual_behrend] with j hj
  exact hj.trans (div_le_div_of_nonneg_right (by exact_mod_cast Erdos142SparseRoth.roth_le_three (smallScale j)) (by positivity))

/-- The interface of the finite container proof implies exactly the dyadic seed statement. -/
theorem seed_of_family
    (containers : ∀ {N M:ℕ}, 0<N → 0<M → M≤N → ∀ {τ:ℝ}, 0<τ → τ≤1/72 →
      ∃ Cs:Finset (Finset ℕ), Cs.card≤(4*N+1)^(⌊288*τ*N⌋₊+1) ∧
        (∀ C∈Cs, C⊆Icc 1 N ∧ (C.card:ℝ)≤8*N*((Erdos142.r 3 M:ℝ)/M)+6*M/τ^2) ∧
        ∀ B:Finset ℕ, B⊆Icc 1 N → (B:Set ℕ).IsAPOfLengthFree 3 → ∃ C∈Cs,B⊆C) :
    ∃ C:ℝ, 0<C ∧ ∀ᶠ j:ℕ in atTop,
      ∃ X:Finset ℕ, X⊆Icc 1 (largeScale j) ∧ (X:Set ℕ).IsAPOfLengthFree 4 ∧ 0<X.card ∧
        ∀ B:Finset ℕ, B⊆X → (B:Set ℕ).IsAPOfLengthFree 3 →
          (B.card:ℝ)≤C*((Erdos142.r 3 (smallScale j):ℝ)/smallScale j)*X.card := by
  let ρ := fun j:ℕ => (Erdos142.r 3 (smallScale j):ℝ)/smallScale j
  refine ⟨8*(8+6+1),by norm_num,?_⟩
  have grow:Tendsto (fun j:ℕ => (largeScale j:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp growth_large
  filter_upwards [seed_from_containers ρ upstream_density_floor 8 6 (by norm_num) (by norm_num),
    grow.eventually eventual_room] with j hit room
  have hn:0<largeScale j := by dsimp [largeScale]; positivity
  have hm:0<smallScale j := by dsimp [smallScale]; positivity
  obtain ⟨Cs,hcard,hcaps,hcover⟩:=containers hn hm (small_to_large j)
    (Real.rpow_pos_of_pos (by exact_mod_cast hn) (-(35/100:ℝ))) room.1
  obtain ⟨X,hsub,hsize,hfree,_,hcap⟩:=hit Cs hcard hcaps
  refine ⟨X,hsub,?_,?_,?_⟩
  · have hn4 : ¬ ∃ a d:ℕ, 0<d ∧ ∀ i<4, a+i*d ∈ (X:Set ℕ) := by
      rintro ⟨a,d,hd,h⟩
      apply hfree a d hd
      simpa [insert_subset_iff, two_mul, Nat.add_assoc] using
        And.intro (h 0 (by decide)) (And.intro (h 1 (by decide))
          (And.intro (h 2 (by decide)) (h 3 (by decide))))
    simpa only [Nat.cast_ofNat] using
      (Erdos142SparseRoth.apFree_iff (A:=(X:Set ℕ)) (k:=4) (by decide)).mpr hn4
  · by_contra! hz
    have z:X.card=0 := by omega
    simp [z] at hsize
  · intro B hB hf
    obtain ⟨D,hD,hBD⟩:=hcover B (hB.trans hsub) hf
    have h' : B⊆X∩D := subset_inter hB hBD
    exact (show (B.card:ℝ)≤((X∩D).card:ℝ) by exact_mod_cast card_le_card h').trans
      (hcap D hD).le

end Erdos142SparseParams

/- Hypergraph containers -/

/-
Ported by @marcusbuffett from peilinliu66-dev/jsp539-erdos664-formalization at
42460b43c0f3, Apache-2.0. Copyright 2026 The JSP539 Formalization Authors.
This combines the original files and adapts them to the pinned Lean environment.
Jiaxi Nie proved the exact-design result. The container argument follows
Marcelo Campos and Wojciech Samotij. The five LicensedContainers modules
are adapted from plby/lean-proofs at 8822f7ddef30fadbd92e1c6ab4ed897af356af5e,
copyright 2026 The Lean-Proofs Authors, under the Apache License, Version 2.0.
-/
section
-- LicensedContainers.DesignHypergraph
/-
Copyright 2026 The Lean-Proofs Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-
# Elementary finite hypergraphs

This file supplies the set-system language used in the proof of the exponential
upper bound for induced Ramsey numbers.  A hypergraph is a `Finset` of `Finset`s;
in particular, parallel edges are deliberately excluded.  The definitions here
are finite and computable.  No choice of an ambient vertex set is stored: when a
finite universe is needed, it is supplied by a `Fintype` instance.
-/

open scoped BigOperators


namespace Erdos565

/-- A finite simple hypergraph on `V`. -/
abbrev DesignHypergraph (V : Type*) := Finset (Finset V)

namespace DesignHypergraph

variable {V W U : Type*}

section Basic

variable [DecidableEq V]

/-- The hypergraph obtained by retaining only edges contained in `X`. -/
def restrict (H : DesignHypergraph V) (X : Finset V) : DesignHypergraph V :=
  H.filter fun e => e ⊆ X

@[simp] theorem mem_restrict {H : DesignHypergraph V} {X e : Finset V} :
    e ∈ H.restrict X ↔ e ∈ H ∧ e ⊆ X := by
  simp [restrict]

@[simp] theorem restrict_empty (H : DesignHypergraph V) :
    H.restrict ∅ = H.filter (fun e => e = ∅) := by
  ext e
  simp [Finset.subset_empty]

@[simp] theorem restrict_univ [Fintype V] (H : DesignHypergraph V) :
    H.restrict Finset.univ = H := by
  ext e
  simp

@[simp] theorem restrict_restrict (H : DesignHypergraph V) (X Y : Finset V) :
    (H.restrict X).restrict Y = H.restrict (X ∩ Y) := by
  ext e
  simp only [mem_restrict]
  constructor
  · rintro ⟨⟨he, heX⟩, heY⟩
    exact ⟨he, Finset.subset_inter heX heY⟩
  · rintro ⟨he, heXY⟩
    exact ⟨⟨he, heXY.trans Finset.inter_subset_left⟩,
      heXY.trans Finset.inter_subset_right⟩

/-- The traces `e ∩ X` of all edges on `X`. -/
def trace (H : DesignHypergraph V) (X : Finset V) : DesignHypergraph V :=
  H.image fun e => e ∩ X

@[simp] theorem mem_trace {H : DesignHypergraph V} {X t : Finset V} :
    t ∈ H.trace X ↔ ∃ e ∈ H, e ∩ X = t := by
  simp [trace]

@[simp] theorem trace_empty (H : DesignHypergraph V) : H.trace ∅ = {∅} ↔ H.Nonempty := by
  constructor
  · intro h
    by_contra hH
    have : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hH
    simp [this, trace] at h
  · intro hH
    ext e
    simp only [mem_trace, Finset.inter_empty, Finset.mem_singleton]
    constructor
    · rintro ⟨_, _, rfl⟩
      rfl
    · rintro rfl
      obtain ⟨e, he⟩ := hH
      exact ⟨e, he, rfl⟩

/-- Delete all vertices of `X` from every edge. -/
def deleteVertices (H : DesignHypergraph V) (X : Finset V) : DesignHypergraph V :=
  H.image fun e => e \ X

@[simp] theorem mem_deleteVertices {H : DesignHypergraph V} {X t : Finset V} :
    t ∈ H.deleteVertices X ↔ ∃ e ∈ H, e \ X = t := by
  simp [deleteVertices]

/-- The `k`-uniform layer of a hypergraph. -/
def layer (H : DesignHypergraph V) (k : ℕ) : DesignHypergraph V :=
  H.filter fun e => e.card = k

omit [DecidableEq V] in
@[simp] theorem mem_layer {H : DesignHypergraph V} {k : ℕ} {e : Finset V} :
    e ∈ H.layer k ↔ e ∈ H ∧ e.card = k := by
  simp [layer]

omit [DecidableEq V] in
theorem layer_subset (H : DesignHypergraph V) (k : ℕ) : H.layer k ⊆ H := by
  classical
  intro e he
  exact (mem_layer.mp he).1

/-- Every edge has exactly `k` vertices. -/
def IsUniform (H : DesignHypergraph V) (k : ℕ) : Prop :=
  ∀ e ∈ H, e.card = k

omit [DecidableEq V] in
theorem isUniform_iff_layer_eq (H : DesignHypergraph V) (k : ℕ) :
    H.IsUniform k ↔ H.layer k = H := by
  classical
  constructor
  · intro h
    apply Finset.Subset.antisymm (layer_subset H k)
    intro e he
    exact mem_layer.mpr ⟨he, h e he⟩
  · intro h e he
    have : e ∈ H.layer k := h.symm ▸ he
    exact (mem_layer.mp this).2

omit [DecidableEq V] in
theorem IsUniform.card_eq {H : DesignHypergraph V} {k : ℕ} (hH : H.IsUniform k)
    {e : Finset V} (he : e ∈ H) : e.card = k :=
  hH e he

omit [DecidableEq V] in
theorem IsUniform.subset_card_eq {H : DesignHypergraph V} {k : ℕ} (hH : H.IsUniform k)
    {e f : Finset V} (he : e ∈ H) (hf : f ∈ H) (hef : e ⊆ f) : e = f := by
  exact Finset.eq_of_subset_of_card_le hef (by simp [hH e he, hH f hf])

/-- Every edge has at most `k` vertices. -/
def IsBounded (H : DesignHypergraph V) (k : ℕ) : Prop :=
  ∀ e ∈ H, e.card ≤ k

omit [DecidableEq V] in
theorem IsUniform.isBounded {H : DesignHypergraph V} {k : ℕ} (hH : H.IsUniform k) :
    H.IsBounded k := by
  intro e he
  exact (hH e he).le

/-- The set of vertices occurring in at least one edge. -/
def vertices (H : DesignHypergraph V) : Finset V :=
  H.biUnion id

@[simp] theorem mem_vertices {H : DesignHypergraph V} {v : V} :
    v ∈ H.vertices ↔ ∃ e ∈ H, v ∈ e := by
  simp [vertices]

@[simp] theorem vertices_empty : (DesignHypergraph.vertices (∅ : DesignHypergraph V)) = ∅ := by
  ext v
  simp

/-- Number of edges containing `S`. -/
def degree (H : DesignHypergraph V) (S : Finset V) : ℕ :=
  (H.filter fun e => S ⊆ e).card

@[simp] theorem degree_empty (H : DesignHypergraph V) : H.degree ∅ = H.card := by
  simp [degree]

end Basic

section Links

variable [DecidableEq V]

/-- The (non-strict) link at `S`: remove `S` from every edge containing it. -/
def link (H : DesignHypergraph V) (S : Finset V) : DesignHypergraph V :=
  (H.filter fun e => S ⊆ e).image fun e => e \ S

@[simp] theorem mem_link {H : DesignHypergraph V} {S t : Finset V} :
    t ∈ H.link S ↔ ∃ e ∈ H, S ⊆ e ∧ e \ S = t := by
  simp [link, and_assoc]

/-- The strict link omits the empty remainder, equivalently edges equal to `S`. -/
def strictLink (H : DesignHypergraph V) (S : Finset V) : DesignHypergraph V :=
  (H.link S).erase ∅

@[simp] theorem mem_strictLink {H : DesignHypergraph V} {S t : Finset V} :
    t ∈ H.strictLink S ↔ t ≠ ∅ ∧ ∃ e ∈ H, S ⊆ e ∧ e \ S = t := by
  simp [strictLink, and_left_comm]

theorem strictLink_subset_link (H : DesignHypergraph V) (S : Finset V) :
    H.strictLink S ⊆ H.link S := by
  exact Finset.erase_subset _ _

@[simp] theorem link_empty (H : DesignHypergraph V) : H.link ∅ = H := by
  ext t
  simp

theorem link_edge_disjoint {H : DesignHypergraph V} {S t : Finset V} (ht : t ∈ H.link S) :
    Disjoint t S := by
  obtain ⟨e, he, hSe, rfl⟩ := mem_link.mp ht
  exact Finset.disjoint_sdiff.symm

end Links

section Closures

variable [Fintype V] [DecidableEq V]

/-- All vertex sets which contain an edge of `H`. -/
def upClosure (H : DesignHypergraph V) : DesignHypergraph V :=
  Finset.univ.powerset.filter fun S => ∃ e ∈ H, e ⊆ S

@[simp] theorem mem_upClosure {H : DesignHypergraph V} {S : Finset V} :
    S ∈ H.upClosure ↔ ∃ e ∈ H, e ⊆ S := by
  simp [upClosure]

/-- All vertex sets which strictly contain an edge of `H`. -/
def strictUpClosure (H : DesignHypergraph V) : DesignHypergraph V :=
  Finset.univ.powerset.filter fun S => ∃ e ∈ H, e ⊂ S

@[simp] theorem mem_strictUpClosure {H : DesignHypergraph V} {S : Finset V} :
    S ∈ H.strictUpClosure ↔ ∃ e ∈ H, e ⊂ S := by
  simp [strictUpClosure]

theorem subset_upClosure (H : DesignHypergraph V) : H ⊆ H.upClosure := by
  intro e he
  exact mem_upClosure.mpr ⟨e, he, Finset.Subset.rfl⟩

theorem upClosure_upward {H : DesignHypergraph V} {S T : Finset V}
    (hS : S ∈ H.upClosure) (hST : S ⊆ T) : T ∈ H.upClosure := by
  obtain ⟨e, he, heS⟩ := mem_upClosure.mp hS
  exact mem_upClosure.mpr ⟨e, he, heS.trans hST⟩

@[simp] theorem upClosure_upClosure (H : DesignHypergraph V) :
    H.upClosure.upClosure = H.upClosure := by
  apply Finset.Subset.antisymm
  · intro S hS
    obtain ⟨T, hT, hTS⟩ := mem_upClosure.mp hS
    exact upClosure_upward hT hTS
  · exact subset_upClosure H.upClosure

@[simp] theorem upClosure_empty : (∅ : DesignHypergraph V).upClosure = ∅ := by
  ext S
  simp

end Closures

section CoverAndIndependence

variable [DecidableEq V]

/-- `C` covers `H` if every edge of `H` contains some member of `C`. -/
def Covers (C H : DesignHypergraph V) : Prop :=
  ∀ e ∈ H, ∃ c ∈ C, c ⊆ e

omit [DecidableEq V] in
theorem Covers.trans {A B C : DesignHypergraph V} (hAB : A.Covers B) (hBC : B.Covers C) :
    A.Covers C := by
  intro e he
  obtain ⟨b, hb, hbe⟩ := hBC e he
  obtain ⟨a, ha, hab⟩ := hAB b hb
  exact ⟨a, ha, hab.trans hbe⟩

/-- A set is independent when it contains no edge. -/
def IsIndependent (H : DesignHypergraph V) (A : Finset V) : Prop :=
  ∀ e ∈ H, ¬ e ⊆ A

omit [DecidableEq V] in
theorem IsIndependent.mono {H : DesignHypergraph V} {A B : Finset V}
    (hA : H.IsIndependent A) (hBA : B ⊆ A) : H.IsIndependent B := by
  intro e he heB
  exact hA e he (heB.trans hBA)

omit [DecidableEq V] in
theorem IsIndependent.anti_hypergraph {H K : DesignHypergraph V} {A : Finset V}
    (hK : K.IsIndependent A) (hHK : H ⊆ K) : H.IsIndependent A := by
  intro e he
  exact hK e (hHK he)

end CoverAndIndependence

section Maps

variable [DecidableEq V] [DecidableEq W] [DecidableEq U]

/-- Push every edge forward along a map. -/
def map (f : V → W) (H : DesignHypergraph V) : DesignHypergraph W :=
  H.image fun e => e.image f

omit [DecidableEq V] in
@[simp] theorem mem_map {f : V → W} {H : DesignHypergraph V} {t : Finset W} :
    t ∈ H.map f ↔ ∃ e ∈ H, e.image f = t := by
  simp [map]

@[simp] theorem map_id (H : DesignHypergraph V) : H.map id = H := by
  ext e
  simp

/-- Pull a hypergraph back along `f`, considering every subset of the finite domain. -/
def comap [Fintype V] (f : V → W) (K : DesignHypergraph W) : DesignHypergraph V :=
  Finset.univ.powerset.filter fun e => e.image f ∈ K

omit [DecidableEq V] in
@[simp] theorem mem_comap [Fintype V] {f : V → W} {K : DesignHypergraph W}
    {e : Finset V} : e ∈ K.comap f ↔ e.image f ∈ K := by
  simp [comap]

end Maps

section Weights

variable [DecidableEq V]

/-- Sum an arbitrary edge weight over a hypergraph. -/
def weight {R : Type*} [AddCommMonoid R] (H : DesignHypergraph V) (w : Finset V → R) : R :=
  ∑ e ∈ H, w e

omit [DecidableEq V] in
@[simp] theorem weight_empty {R : Type*} [AddCommMonoid R] (w : Finset V → R) :
    weight (∅ : DesignHypergraph V) w = 0 := by
  simp [weight]

omit [DecidableEq V] in
@[simp] theorem weight_zero {R : Type*} [AddCommMonoid R] (H : DesignHypergraph V) :
    H.weight (fun _ => (0 : R)) = 0 := by
  simp [weight]

theorem weight_union {R : Type*} [AddCommMonoid R] {H K : DesignHypergraph V}
    (hdis : Disjoint H K) (w : Finset V → R) :
    (H ∪ K).weight w = H.weight w + K.weight w := by
  simp [weight, Finset.sum_union hdis]

theorem weight_sdiff_add_weight_inter {R : Type*} [AddCommMonoid R]
    (H K : DesignHypergraph V) (w : Finset V → R) :
    (H \ K).weight w + (H ∩ K).weight w = H.weight w := by
  rw [← weight_union]
  · congr
    exact Finset.sdiff_union_inter H K
  · exact Finset.disjoint_sdiff_inter H K

omit [DecidableEq V] in
theorem weight_nonneg (H : DesignHypergraph V) {w : Finset V → ℝ}
    (hw : ∀ e ∈ H, 0 ≤ w e) : 0 ≤ H.weight w := by
  exact Finset.sum_nonneg hw

omit [DecidableEq V] in
theorem weight_mono {H K : DesignHypergraph V} (hHK : H ⊆ K) {w : Finset V → ℝ}
    (hw : ∀ e ∈ K, 0 ≤ w e) : H.weight w ≤ K.weight w := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hHK (fun e heK _ => hw e heK)

/-- The standard `p`-weight `∑ₑ p ^ |e|`. -/
def pWeight (H : DesignHypergraph V) (p : ℝ) : ℝ :=
  H.weight fun e => p ^ e.card

omit [DecidableEq V] in
@[simp] theorem pWeight_empty (p : ℝ) : pWeight (∅ : DesignHypergraph V) p = 0 := by
  classical
  simp [pWeight]

omit [DecidableEq V] in
theorem pWeight_nonneg (H : DesignHypergraph V) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ H.pWeight p := by
  classical
  exact H.weight_nonneg fun e _ => pow_nonneg hp _

omit [DecidableEq V] in
theorem pWeight_mono {H K : DesignHypergraph V} (hHK : H ⊆ K) {p : ℝ} (hp : 0 ≤ p) :
    H.pWeight p ≤ K.pWeight p := by
  classical
  exact weight_mono hHK (fun e _ => pow_nonneg hp e.card)

omit [DecidableEq V] in
theorem pWeight_layer (H : DesignHypergraph V) (p : ℝ) (k : ℕ) :
    (H.layer k).pWeight p = (H.layer k).card * p ^ k := by
  classical
  rw [pWeight, weight]
  calc
    ∑ e ∈ H.layer k, p ^ e.card = ∑ _e ∈ H.layer k, p ^ k := by
      apply Finset.sum_congr rfl
      intro e he
      rw [(mem_layer.mp he).2]
    _ = (H.layer k).card * p ^ k := by simp

end Weights

end DesignHypergraph

end Erdos565
end
section
-- LicensedContainers.ContainerInvariants
/-
Copyright 2026 The Lean-Proofs Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-
# Structural invariants for the Campos--Samotij update

The deterministic container algorithm repeatedly replaces a finite family
`H` by

`(H \ F.upClosure) ∪ F`.

Thus all old edges containing a new edge are deleted before the new family is
inserted.  This file proves the finite structural facts used by the algorithm:
the generated up-set grows, antichains and input-independence are preserved,
and the link of a uniform layer has the expected rank.  No quantitative weight
assumption is used here.
-/


namespace Erdos565
namespace DesignHypergraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- No two edges of `H` properly contain one another. -/
def IsAntichain (H : DesignHypergraph V) : Prop :=
  ∀ ⦃A⦄, A ∈ H → ∀ ⦃B⦄, B ∈ H → A ⊆ B → A = B

/-- Every edge in `H` is nonempty. -/
def HasNonemptyEdges (H : DesignHypergraph V) : Prop :=
  ∀ ⦃A⦄, A ∈ H → A.Nonempty

/-- The vertices which are not forbidden by a singleton edge. -/
def containerVertices (H : DesignHypergraph V) : Finset V :=
  Finset.univ.filter fun v => ({v} : Finset V) ∉ H

/-- The layer consisting of edges with at least two vertices. -/
def aboveOne (H : DesignHypergraph V) : DesignHypergraph V :=
  H.filter fun e => 2 ≤ e.card

/-- Delete all old edges containing a member of `F`, then insert `F`. -/
def update (H F : DesignHypergraph V) : DesignHypergraph V :=
  (H \ F.upClosure) ∪ F

/-- The finite rank used to prove termination of the update algorithm. -/
def upRank (H : DesignHypergraph V) : ℕ :=
  H.upClosure.card

@[simp] theorem mem_containerVertices {H : DesignHypergraph V} {v : V} :
    v ∈ H.containerVertices ↔ ({v} : Finset V) ∉ H := by
  simp [containerVertices]

omit [DecidableEq V] [Fintype V] in
@[simp] theorem mem_aboveOne {H : DesignHypergraph V} {e : Finset V} :
    e ∈ H.aboveOne ↔ e ∈ H ∧ 2 ≤ e.card := by
  simp [aboveOne]

@[simp] theorem mem_update {H F : DesignHypergraph V} {e : Finset V} :
    e ∈ H.update F ↔ (e ∈ H ∧ e ∉ F.upClosure) ∨ e ∈ F := by
  simp [update]

omit [DecidableEq V] [Fintype V] in
theorem IsUniform.isAntichain {H : DesignHypergraph V} {s : ℕ}
    (hH : H.IsUniform s) : H.IsAntichain := by
  classical
  intro A hAH B hBH hAB
  exact hH.subset_card_eq hAH hBH hAB

omit [DecidableEq V] [Fintype V] in
theorem IsAntichain.subset_card_eq {H : DesignHypergraph V} (hH : H.IsAntichain)
    {A B : Finset V} (hAH : A ∈ H) (hBH : B ∈ H) (hAB : A ⊆ B) : A = B :=
  hH hAH hBH hAB

/-- A proper subset of an edge of an antichain lies outside its generated
up-set. -/
theorem IsAntichain.ssubset_not_mem_upClosure {H : DesignHypergraph V}
    (hH : H.IsAntichain) {A E : Finset V} (hEH : E ∈ H) (hAE : A ⊂ E) :
    A ∉ H.upClosure := by
  intro hA
  obtain ⟨D, hDH, hDA⟩ := mem_upClosure.mp hA
  have hDE : D ⊆ E := hDA.trans hAE.1
  have hEq : D = E := hH hDH hEH hDE
  exact hAE.2 (hEq ▸ hDA)

/-- An update never loses any set in the old generated up-set. -/
theorem upClosure_subset_update (H F : DesignHypergraph V) :
    H.upClosure ⊆ (H.update F).upClosure := by
  intro A hA
  obtain ⟨E, hEH, hEA⟩ := mem_upClosure.mp hA
  by_cases hEF : E ∈ F.upClosure
  · obtain ⟨B, hBF, hBE⟩ := mem_upClosure.mp hEF
    exact mem_upClosure.mpr ⟨B, mem_update.mpr (Or.inr hBF), hBE.trans hEA⟩
  · exact mem_upClosure.mpr ⟨E, mem_update.mpr (Or.inl ⟨hEH, hEF⟩), hEA⟩

theorem mem_upClosure_update_of_mem {H F : DesignHypergraph V} {A : Finset V}
    (hAF : A ∈ F) : A ∈ (H.update F).upClosure := by
  exact mem_upClosure.mpr ⟨A, mem_update.mpr (Or.inr hAF), Finset.Subset.rfl⟩

/-- Inserting one edge outside the old up-set makes the generated up-set
strictly larger. -/
theorem upClosure_ssubset_update {H F : DesignHypergraph V}
    (hnew : ∃ A ∈ F, A ∉ H.upClosure) :
    H.upClosure ⊂ (H.update F).upClosure := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨upClosure_subset_update H F, ?_⟩
  obtain ⟨A, hAF, hAold⟩ := hnew
  intro heq
  exact hAold (heq ▸ mem_upClosure_update_of_mem hAF)

theorem upRank_lt_update {H F : DesignHypergraph V}
    (hnew : ∃ A ∈ F, A ∉ H.upClosure) :
    H.upRank < (H.update F).upRank := by
  exact Finset.card_lt_card (upClosure_ssubset_update hnew)

/-- The exact antichain invariant for a replacement step.  The hypothesis
`houtside` is essential in the old-edge/new-edge orientation. -/
theorem IsAntichain.update {H F : DesignHypergraph V}
    (hH : H.IsAntichain) (hF : F.IsAntichain)
    (houtside : ∀ ⦃A⦄, A ∈ F → A ∉ H.upClosure) :
    (H.update F).IsAntichain := by
  intro A hA B hB hAB
  rw [mem_update] at hA hB
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact hH hA.1 hB.1 hAB
  · exfalso
    exact (houtside hB) (mem_upClosure.mpr ⟨A, hA.1, hAB⟩)
  · exfalso
    exact hB.2 (mem_upClosure.mpr ⟨A, hA, hAB⟩)
  · exact hF hA hB hAB

theorem HasNonemptyEdges.update {H F : DesignHypergraph V}
    (hH : H.HasNonemptyEdges) (hF : F.HasNonemptyEdges) :
    (H.update F).HasNonemptyEdges := by
  intro E hE
  rw [mem_update] at hE
  exact hE.elim (fun h => hH h.1) (fun h => hF h)

theorem IsBounded.update {H F : DesignHypergraph V} {s : ℕ}
    (hH : H.IsBounded s) (hF : F.IsBounded s) :
    (H.update F).IsBounded s := by
  intro E hE
  rw [mem_update] at hE
  exact hE.elim (fun h => hH E h.1) (fun h => hF E h)

theorem IsIndependent.update {H F : DesignHypergraph V} {I : Finset V}
    (hH : H.IsIndependent I) (hF : F.IsIndependent I) :
    (H.update F).IsIndependent I := by
  intro E hE
  rw [mem_update] at hE
  exact hE.elim (fun h => hH E h.1) (fun h => hF E h)

omit [DecidableEq V] [Fintype V] in
theorem isIndependent_singleton {L I : Finset V} (hLI : ¬ L ⊆ I) :
    (singleton L : DesignHypergraph V).IsIndependent I := by
  intro E hE
  have hEL : E = L := by simpa using hE
  subst E
  exact hLI

omit [Fintype V] in
/-- If the seed is contained in an independent input, then the corresponding
link is independent as well. -/
theorem IsIndependent.link_of_subset {H : DesignHypergraph V} {I L : Finset V}
    (hI : H.IsIndependent I) (hLI : L ⊆ I) :
    (H.link L).IsIndependent I := by
  intro F hF hFI
  obtain ⟨E, hEH, hLE, rfl⟩ := mem_link.mp hF
  apply hI E hEH
  intro x hxE
  by_cases hxL : x ∈ L
  · exact hLI hxL
  · exact hFI (Finset.mem_sdiff.mpr ⟨hxE, hxL⟩)

/-- Every independent input is contained in the current container vertex
set. -/
theorem IsIndependent.subset_containerVertices {H : DesignHypergraph V} {I : Finset V}
    (hI : H.IsIndependent I) : I ⊆ H.containerVertices := by
  intro v hvI
  rw [mem_containerVertices]
  intro hsv
  exact hI {v} hsv (by simpa using hvI)

/-- Every edge of size at least two in an antichain is supported on the
container vertices. -/
theorem IsAntichain.aboveOne_subset_containerVertices {H : DesignHypergraph V}
    (hH : H.IsAntichain) :
    ∀ ⦃E⦄, E ∈ H.aboveOne → E ⊆ H.containerVertices := by
  intro E hE v hvE
  obtain ⟨hEH, hcard⟩ := mem_aboveOne.mp hE
  rw [mem_containerVertices]
  intro hsv
  have heq : ({v} : Finset V) = E := hH hsv hEH (by simpa using hvE)
  have : E.card = 1 := by simp [← heq]
  omega

/-- If the generated up-set of `H₀` is contained in that of `H`, then the
non-singleton edges of `H` cover every old edge supported on the current
container. -/
theorem cover_restrict_by_aboveOne {H₀ H : DesignHypergraph V}
    (hup : H₀.upClosure ⊆ H.upClosure) (hne : H.HasNonemptyEdges) :
    H.aboveOne.Covers (H₀.restrict H.containerVertices) := by
  intro E hE
  have hEH₀ : E ∈ H₀ := (mem_restrict.mp hE).1
  have hEC : E ⊆ H.containerVertices := (mem_restrict.mp hE).2
  have hEup₀ : E ∈ H₀.upClosure :=
    mem_upClosure.mpr ⟨E, hEH₀, Finset.Subset.rfl⟩
  obtain ⟨L, hLH, hLE⟩ := mem_upClosure.mp (hup hEup₀)
  have hLcard : 2 ≤ L.card := by
    have hpos : 0 < L.card := Finset.card_pos.mpr (hne hLH)
    have hneone : L.card ≠ 1 := by
      intro hcard
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
      have hvE : v ∈ E := hLE (by simp)
      exact (mem_containerVertices.mp (hEC hvE)) hLH
    omega
  exact ⟨L, mem_aboveOne.mpr ⟨hLH, hLcard⟩, hLE⟩

/- ## Uniform layers and links -/

omit [Fintype V] in
theorem link_layer_isUniform (H : DesignHypergraph V) (a : ℕ) (L : Finset V) :
    (H.layer a).link L |>.IsUniform (a - L.card) := by
  intro F hF
  obtain ⟨E, hE, hLE, rfl⟩ := mem_link.mp hF
  rw [Finset.card_sdiff_of_subset hLE, (mem_layer.mp hE).2]

omit [Fintype V] in
theorem link_layer_hasNonemptyEdges {H : DesignHypergraph V} {a : ℕ} {L : Finset V}
    (hLnot : L ∉ H) : ((H.layer a).link L).HasNonemptyEdges := by
  intro F hF
  obtain ⟨E, hE, hLE, rfl⟩ := mem_link.mp hF
  rw [Finset.sdiff_nonempty]
  intro hEL
  have hEq : E = L := Finset.Subset.antisymm hEL hLE
  exact hLnot (hEq ▸ (mem_layer.mp hE).1)

omit [Fintype V] in
/-- A link edge at a nonempty seed is a proper subset of the old edge which
generated it. -/
theorem link_layer_edge_ssubset {H : DesignHypergraph V} {a : ℕ} {L F : Finset V}
    (hL : L.Nonempty) (hF : F ∈ (H.layer a).link L) :
    ∃ E ∈ H, F ⊂ E := by
  obtain ⟨E, hE, hLE, rfl⟩ := mem_link.mp hF
  refine ⟨E, (mem_layer.mp hE).1,
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩⟩
  intro hEq
  obtain ⟨v, hvL⟩ := hL
  have hvE : v ∈ E := hLE hvL
  have hvDiff : v ∈ E \ L := hEq.symm ▸ hvE
  exact (Finset.mem_sdiff.mp hvDiff).2 hvL

theorem IsAntichain.link_layer_outside_upClosure {H : DesignHypergraph V} {a : ℕ}
    {L : Finset V} (hH : H.IsAntichain) (hL : L.Nonempty) :
    ∀ ⦃F⦄, F ∈ (H.layer a).link L → F ∉ H.upClosure := by
  intro F hF
  obtain ⟨E, hEH, hFE⟩ := link_layer_edge_ssubset hL hF
  exact hH.ssubset_not_mem_upClosure hEH hFE

/-- The seed itself lies outside the current up-set whenever it extends to a
current edge but is not itself a current edge. -/
theorem IsAntichain.seed_outside_upClosure {H : DesignHypergraph V} {a : ℕ}
    {L : Finset V} (hH : H.IsAntichain) (hLnot : L ∉ H)
    (hext : ∃ E ∈ H.layer a, L ⊆ E) : L ∉ H.upClosure := by
  obtain ⟨E, hE, hLE⟩ := hext
  have hne : L ≠ E := by
    intro hEq
    exact hLnot (hEq ▸ (mem_layer.mp hE).1)
  exact hH.ssubset_not_mem_upClosure (mem_layer.mp hE).1
    (Finset.ssubset_iff_subset_ne.mpr ⟨hLE, hne⟩)

omit [DecidableEq V] [Fintype V] in
theorem seed_card_lt_layer {H : DesignHypergraph V} {a : ℕ} {L : Finset V}
    (hext : ∃ E ∈ H.layer a, L ⊆ E) (hLnot : L ∉ H) : L.card < a := by
  classical
  obtain ⟨E, hE, hLE⟩ := hext
  have hproper : L ⊂ E := Finset.ssubset_iff_subset_ne.mpr ⟨hLE, by
    intro hEq
    exact hLnot (hEq ▸ (mem_layer.mp hE).1)⟩
  simpa [(mem_layer.mp hE).2] using Finset.card_lt_card hproper

omit [Fintype V] in
/-- Links compose by taking the union of disjoint seeds.  This is the exact
identity used in the maximal-seed proof for a positive update. -/
theorem link_link_of_disjoint [Finite V] (H : DesignHypergraph V) {A B : Finset V}
    (hAB : Disjoint A B) :
    (H.link A).link B = H.link (A ∪ B) := by
  classical
  let := Fintype.ofFinite V
  ext t
  constructor
  · intro ht
    obtain ⟨g, hg, hBg, hgt⟩ := mem_link.mp ht
    obtain ⟨e, he, hAe, heg⟩ := mem_link.mp hg
    refine mem_link.mpr ⟨e, he, ?_, ?_⟩
    · exact Finset.union_subset hAe (hBg.trans (heg ▸ Finset.sdiff_subset))
    · subst g
      simpa only [sdiff_sdiff, Finset.sup_eq_union] using hgt
  · intro ht
    obtain ⟨e, he, hABe, het⟩ := mem_link.mp ht
    have hAe : A ⊆ e := Finset.subset_union_left.trans hABe
    have hBe : B ⊆ e := Finset.subset_union_right.trans hABe
    have hBdiff : B ⊆ e \ A := by
      intro x hxB
      exact Finset.mem_sdiff.mpr
        ⟨hBe hxB, fun hxA => (Finset.disjoint_left.mp hAB) hxA hxB⟩
    refine mem_link.mpr ⟨e \ A, mem_link.mpr ⟨e, he, hAe, rfl⟩, hBdiff, ?_⟩
    simpa only [sdiff_sdiff, Finset.sup_eq_union] using het

omit [Fintype V] in
theorem link_singleton_of_subset {E L : Finset V} (hLE : L ⊆ E) :
    (({E} : DesignHypergraph V).link L) = {E \ L} := by
  ext t
  simp only [mem_link, Finset.mem_singleton]
  constructor
  · rintro ⟨D, rfl, _, rfl⟩
    rfl
  · rintro rfl
    exact ⟨E, rfl, hLE, rfl⟩

omit [Fintype V] in
theorem link_singleton_of_not_subset {E L : Finset V} (hLE : ¬ L ⊆ E) :
    (({E} : DesignHypergraph V).link L) = ∅ := by
  ext t
  simp [mem_link, hLE]

end DesignHypergraph
end Erdos565
end

section
-- LicensedContainers.ContainerWeight
/-
Copyright 2026 The Lean-Proofs Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
# Weight bookkeeping for the finite container algorithm

This file contains the quantitative, but still purely finite, part of the
Campos--Samotij container algorithm.  It is deliberately independent of the
recursive implementation of the algorithm: the latter can instantiate the
lemmas below with its successive antichains.
-/

open scoped BigOperators

namespace Erdos565
namespace ContainerWeight

variable {V : Type*} [Fintype V] [DecidableEq V]

open DesignHypergraph

omit [Fintype V] in
/-- Deleting a fixed subset is injective on the sets which contain it. -/
theorem sdiff_injective_on_supersets (L : Finset V) :
    Set.InjOn (fun E : Finset V => E \ L) {E | L ⊆ E} := by
  intro A hLA B hLB h
  rw [Set.mem_ofPred_eq] at hLA hLB
  change A \ L = B \ L at h
  calc
    A = L ∪ (A \ L) := (Finset.union_sdiff_of_subset hLA).symm
    _ = L ∪ (B \ L) := congrArg (fun X => L ∪ X) h
    _ = B := Finset.union_sdiff_of_subset hLB

omit [Fintype V] in
/-- Taking a link does not identify two edges containing the seed. -/
theorem card_link_eq_degree [Finite V] (H : DesignHypergraph V) (L : Finset V) :
    (H.link L).card = H.degree L := by
  classical
  let := Fintype.ofFinite V
  rw [link, degree]
  exact Finset.card_image_iff.mpr fun A hA B hB h =>
    sdiff_injective_on_supersets L (Finset.mem_filter.mp hA).2
      (Finset.mem_filter.mp hB).2 h

omit [Fintype V] in
/-- A link of an `a`-uniform layer is `(a-|L|)`-uniform. -/
theorem link_layer_edge_card {H : DesignHypergraph V} {a : ℕ} {L F : Finset V}
    (hF : F ∈ (H.layer a).link L) : F.card = a - L.card := by
  obtain ⟨E, hE, hLE, rfl⟩ := mem_link.mp hF
  rw [Finset.card_sdiff_of_subset hLE, (mem_layer.mp hE).2]

omit [Fintype V] in
/-- If the seed is smaller than the uniformity, the link has no empty edge. -/
theorem empty_not_mem_link_layer_of_card_lt [Finite V] {H : DesignHypergraph V} {a : ℕ}
    {L : Finset V} (hLa : L.card < a) : ∅ ∉ (H.layer a).link L := by
  classical
  let := Fintype.ofFinite V
  intro h
  have hc : (0 : ℕ) = a - L.card := by
    simpa using link_layer_edge_card h
  omega

omit [Fintype V] in
/-- On a uniform layer and below the top rank, strict and ordinary links agree. -/
theorem strictLink_layer_eq_link_of_card_lt [Finite V] {H : DesignHypergraph V} {a : ℕ}
    {L : Finset V} (hLa : L.card < a) :
    (H.layer a).strictLink L = (H.layer a).link L := by
  classical
  let := Fintype.ofFinite V
  simp [strictLink, empty_not_mem_link_layer_of_card_lt hLa]

omit [Fintype V] in
/-- Exact `p`-weight of a strict link in a uniform layer. -/
theorem pWeight_strictLink_layer [Finite V] {H : DesignHypergraph V} {a : ℕ}
    {L : Finset V} (hLa : L.card < a) (p : ℝ) :
    ((H.layer a).strictLink L).pWeight p =
      (H.layer a).degree L * p ^ (a - L.card) := by
  classical
  let := Fintype.ofFinite V
  rw [strictLink_layer_eq_link_of_card_lt hLa, pWeight, weight]
  calc
    ∑ F ∈ (H.layer a).link L, p ^ F.card =
        ∑ _F ∈ (H.layer a).link L, p ^ (a - L.card) := by
      apply Finset.sum_congr rfl
      intro F hF
      rw [link_layer_edge_card hF]
    _ = ((H.layer a).link L).card * p ^ (a - L.card) := by simp
    _ = (H.layer a).degree L * p ^ (a - L.card) := by
      rw [card_link_eq_degree]

omit [Fintype V] in
/-- The strict-link weight, restored by the weight of the seed, equals the
weight of all layer edges containing the seed. -/
theorem seed_mul_pWeight_strictLink_layer [Finite V] {H : DesignHypergraph V} {a : ℕ}
    {L : Finset V} (hLa : L.card < a) (p : ℝ) :
    p ^ L.card * ((H.layer a).strictLink L).pWeight p =
      (H.layer a).degree L * p ^ a := by
  classical
  let := Fintype.ofFinite V
  rw [pWeight_strictLink_layer hLa]
  calc
    p ^ L.card * ((H.layer a).degree L * p ^ (a - L.card)) =
        (H.layer a).degree L * (p ^ L.card * p ^ (a - L.card)) := by ring
    _ = (H.layer a).degree L * p ^ (L.card + (a - L.card)) := by rw [pow_add]
    _ = (H.layer a).degree L * p ^ a := by congr 2; omega

/-- Incidence double counting for one uniform layer. -/
theorem sum_singleton_degree_layer (H : DesignHypergraph V) (a : ℕ) :
    ∑ v : V, (H.layer a).degree {v} = a * (H.layer a).card := by
  classical
  calc
    ∑ v : V, (H.layer a).degree {v} =
        ∑ v : V, ∑ E ∈ H.layer a, if v ∈ E then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      rw [degree, Finset.card_eq_sum_ones, ← Finset.sum_filter]
      congr 1
      ext E
      simp
    _ = ∑ E ∈ H.layer a, ∑ v : V, if v ∈ E then 1 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ E ∈ H.layer a, E.card := by
      apply Finset.sum_congr rfl
      intro E _
      simp
    _ = ∑ _E ∈ H.layer a, a := by
      apply Finset.sum_congr rfl
      intro E hE
      rw [(mem_layer.mp hE).2]
    _ = a * (H.layer a).card := by simp [mul_comm]

/-- Weighted incidence double counting for one uniform layer.  This is the
identity used to find a seed when the stopping test fails. -/
theorem sum_singleton_strictLink_pWeight_layer (H : DesignHypergraph V) (a : ℕ)
    (ha : 2 ≤ a) (p : ℝ) :
    ∑ v : V, p * ((H.layer a).strictLink {v}).pWeight p =
      (a : ℝ) * (H.layer a).pWeight p := by
  calc
    ∑ v : V, p * ((H.layer a).strictLink {v}).pWeight p =
        ∑ v : V, ((H.layer a).degree {v} : ℝ) * p ^ a := by
      apply Finset.sum_congr rfl
      intro v _
      simpa using seed_mul_pWeight_strictLink_layer
        (H := H) (L := {v}) (a := a) (by simp; omega) p
    _ = ((∑ v : V, (H.layer a).degree {v} : ℕ) : ℝ) * p ^ a := by
      simp [Finset.sum_mul]
    _ = ((a * (H.layer a).card : ℕ) : ℝ) * p ^ a := by
      rw [sum_singleton_degree_layer]
    _ = (a : ℝ) * (H.layer a).pWeight p := by
      rw [pWeight_layer]
      push_cast
      ring

/-- The old edges which strictly contain a fixed seed. -/
def strictSupersets (H : DesignHypergraph V) (L : Finset V) : DesignHypergraph V :=
  H.filter fun E => L ⊂ E

omit [Fintype V] in
@[simp] theorem mem_strictSupersets {H : DesignHypergraph V} {L E : Finset V} :
    E ∈ strictSupersets H L ↔ E ∈ H ∧ L ⊂ E := by
  simp [strictSupersets]

omit [Fintype V] in
theorem union_seed_mem_strictSupersets_of_mem_strictLink [Finite V]
    {H : DesignHypergraph V} {L F : Finset V} (hF : F ∈ H.strictLink L) :
    L ∪ F ∈ strictSupersets H L := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨hne, E, hEH, hLE, hdiff⟩ := mem_strictLink.mp hF
  have hEq : L ∪ F = E := by
    rw [← hdiff]
    exact Finset.union_sdiff_of_subset hLE
  rw [hEq, mem_strictSupersets]
  refine ⟨hEH, Finset.ssubset_iff_subset_ne.mpr ⟨hLE, ?_⟩⟩
  intro hEqLE
  have : E \ L = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr
    (hEqLE ▸ Finset.Subset.rfl)
  exact hne (hdiff ▸ this)

omit [Fintype V] in
theorem union_seed_injective_on_strictLink (H : DesignHypergraph V) (L : Finset V) :
    Set.InjOn (fun F : Finset V => L ∪ F) {F | F ∈ H.strictLink L} := by
  intro F hF G hG hEq
  have hFd : Disjoint F L :=
    link_edge_disjoint (H := H) (S := L) (strictLink_subset_link H L hF)
  have hGd : Disjoint G L :=
    link_edge_disjoint (H := H) (S := L) (strictLink_subset_link H L hG)
  have h := congrArg (fun X : Finset V => X \ L) hEq
  have hdiff : F \ L = G \ L := by simpa [Finset.union_sdiff_left] using h
  calc
    F = F \ L := (Finset.sdiff_eq_self_of_disjoint hFd).symm
    _ = G \ L := hdiff
    _ = G := Finset.sdiff_eq_self_of_disjoint hGd

omit [Fintype V] in
theorem exists_strictLink_union_seed_eq_of_mem_strictSupersets [Finite V]
    {H : DesignHypergraph V} {L E : Finset V} (hE : E ∈ strictSupersets H L) :
    ∃ F ∈ H.strictLink L, L ∪ F = E := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨hEH, hLE⟩ := mem_strictSupersets.mp hE
  refine ⟨E \ L, ?_, Finset.union_sdiff_of_subset hLE.1⟩
  rw [mem_strictLink]
  refine ⟨Finset.nonempty_iff_ne_empty.mp
      (Finset.sdiff_nonempty.mpr (fun hEL => hLE.2 hEL)),
    E, hEH, hLE.1, rfl⟩

omit [Fintype V] in
/-- Restoring the seed restores exactly the original edge weight.  This is
the basic identity behind all charging estimates in the algorithm. -/
theorem seed_mul_pWeight_strictLink [Finite V] (H : DesignHypergraph V) (L : Finset V) (p : ℝ) :
    p ^ L.card * (H.strictLink L).pWeight p =
      (strictSupersets H L).pWeight p := by
  classical
  let := Fintype.ofFinite V
  rw [pWeight, pWeight, weight, weight, Finset.mul_sum]
  refine Finset.sum_bij (fun F _ => L ∪ F) ?_ ?_ ?_ ?_
  · intro F hF
    exact union_seed_mem_strictSupersets_of_mem_strictLink hF
  · intro F hF G hG hEq
    exact union_seed_injective_on_strictLink H L hF hG hEq
  · intro E hE
    obtain ⟨F, hF, hEq⟩ :=
      exists_strictLink_union_seed_eq_of_mem_strictSupersets hE
    exact ⟨F, hF, hEq⟩
  · intro F hF
    have hdis : Disjoint L F :=
      (link_edge_disjoint (H := H) (S := L)
        (strictLink_subset_link H L hF)).symm
    rw [Finset.card_union_of_disjoint hdis, pow_add]

/-- Edges of rank strictly below `s`. -/
def belowRank (H : DesignHypergraph V) (s : ℕ) : DesignHypergraph V :=
  H.filter fun E => E.card < s

omit [DecidableEq V] [Fintype V] in
@[simp] theorem mem_belowRank {H : DesignHypergraph V} {s : ℕ} {E : Finset V} :
    E ∈ belowRank H s ↔ E ∈ H ∧ E.card < s := by
  simp [belowRank]

/-- Edges with at least two vertices. -/
def aboveOne (H : DesignHypergraph V) : DesignHypergraph V :=
  H.filter fun E => 2 ≤ E.card

omit [DecidableEq V] [Fintype V] in
@[simp] theorem mem_aboveOne {H : DesignHypergraph V} {E : Finset V} :
    E ∈ aboveOne H ↔ E ∈ H ∧ 2 ≤ E.card := by
  simp [aboveOne]

/-- Vertices which are not forbidden by a singleton edge. -/
def availableVertices (H : DesignHypergraph V) : Finset V :=
  Finset.univ.filter fun v => ({v} : Finset V) ∉ H

@[simp] theorem mem_availableVertices {H : DesignHypergraph V} {v : V} :
    v ∈ availableVertices H ↔ ({v} : Finset V) ∉ H := by
  simp [availableVertices]

omit [Fintype V] in
/-- `p`-weight is subadditive under union. -/
theorem pWeight_union_le (H K : DesignHypergraph V) {p : ℝ} (hp : 0 ≤ p) :
    (H ∪ K).pWeight p ≤ H.pWeight p + K.pWeight p := by
  have hEq : H ∪ K = H ∪ (K \ H) := by
    ext E
    simp
  have hdis : Disjoint H (K \ H) := by
    rw [Finset.disjoint_left]
    intro E hEH hEK
    exact (Finset.mem_sdiff.mp hEK).2 hEH
  rw [hEq, pWeight, weight_union hdis]
  exact add_le_add_right
    (pWeight_mono (H := K \ H) (K := K) Finset.sdiff_subset (p := p) hp) _

omit [Fintype V] in
/-- Union bound for a finite union of hypergraphs. -/
theorem pWeight_biUnion_le [Finite V] {A : Type*}
    (S : Finset A) (K : A → DesignHypergraph V) {p : ℝ} (hp : 0 ≤ p) :
    DesignHypergraph.pWeight (S.biUnion K) p ≤ ∑ a ∈ S, (K a).pWeight p := by
  classical
  let := Fintype.ofFinite V
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (pWeight_union_le (K a) (S.biUnion K) hp).trans
        (add_le_add le_rfl ih)

omit [Fintype V] in
/-- Every strict link in the below-rank family occurs in the strict link of
one of its uniform layers. -/
theorem strictLink_belowRank_subset_biUnion_layers [Finite V] (H : DesignHypergraph V)
    (L : Finset V) (s : ℕ) :
    (belowRank H s).strictLink L ⊆
      (Finset.range s).biUnion (fun a => (H.layer a).strictLink L) := by
  classical
  let := Fintype.ofFinite V
  intro F hF
  obtain ⟨hne, E, hE, hLE, hdiff⟩ := mem_strictLink.mp hF
  obtain ⟨hEH, hEs⟩ := mem_belowRank.mp hE
  rw [Finset.mem_biUnion]
  refine ⟨E.card, Finset.mem_range.mpr hEs, ?_⟩
  exact mem_strictLink.mpr
    ⟨hne, E, mem_layer.mpr ⟨hEH, rfl⟩, hLE, hdiff⟩

omit [Fintype V] in
/-- Low link bounds on the uniform layers sum to a low link bound on all
edges below the top rank. -/
theorem pWeight_strictLink_belowRank_le_sum_layers [Finite V]
    (H : DesignHypergraph V) (L : Finset V) (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    ((belowRank H s).strictLink L).pWeight p ≤
      ∑ a ∈ Finset.range s, ((H.layer a).strictLink L).pWeight p := by
  classical
  let := Fintype.ofFinite V
  calc
    ((belowRank H s).strictLink L).pWeight p ≤
        DesignHypergraph.pWeight ((Finset.range s).biUnion
          (fun a => (H.layer a).strictLink L)) p :=
      pWeight_mono (strictLink_belowRank_subset_biUnion_layers H L s) hp
    _ ≤ ∑ a ∈ Finset.range s, ((H.layer a).strictLink L).pWeight p :=
      pWeight_biUnion_le _ _ hp

/-- Summing `s` bounds of size `1/(2s)` gives `1/2`. -/
theorem sum_range_le_half {s : ℕ} (hs : 0 < s) {f : ℕ → ℝ}
    (hf : ∀ a ∈ Finset.range s, f a ≤ 1 / (2 * (s : ℝ))) :
    ∑ a ∈ Finset.range s, f a ≤ 1 / 2 := by
  calc
    ∑ a ∈ Finset.range s, f a ≤
        ∑ _a ∈ Finset.range s, 1 / (2 * (s : ℝ)) :=
      Finset.sum_le_sum hf
    _ = (s : ℝ) * (1 / (2 * (s : ℝ))) := by simp
    _ = 1 / 2 := by
      have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
      have hden : (2 : ℝ) * s ≠ 0 := mul_ne_zero (by norm_num) hs0
      rw [mul_one_div]
      rw [div_eq_iff hden]
      ring

omit [Fintype V] in
/-- The form of the low-link invariant consumed by the charging argument. -/
theorem pWeight_strictLink_belowRank_le_half [Finite V]
    (H : DesignHypergraph V) (L : Finset V) {s : ℕ} (hs : 0 < s)
    {p : ℝ} (hp : 0 ≤ p)
    (hlayer : ∀ a ∈ Finset.range s,
      ((H.layer a).strictLink L).pWeight p ≤ 1 / (2 * (s : ℝ))) :
    ((belowRank H s).strictLink L).pWeight p ≤ 1 / 2 := by
  classical
  let := Fintype.ofFinite V
  exact (pWeight_strictLink_belowRank_le_sum_layers H L s hp).trans
    (sum_range_le_half hs hlayer)

/-- Old edges removed by inserting one of the replacement edges. -/
def removedBy (H C : DesignHypergraph V) : DesignHypergraph V :=
  H.filter fun E => ∃ F ∈ C, F ⊆ E

omit [Fintype V] in
@[simp] theorem mem_removedBy {H C : DesignHypergraph V} {E : Finset V} :
    E ∈ removedBy H C ↔ E ∈ H ∧ ∃ F ∈ C, F ⊆ E := by
  simp [removedBy]

omit [Fintype V] in
/-- Removed edges are covered by the strict supersets of replacement edges,
provided no replacement edge was already old. -/
theorem removedBy_subset_biUnion_strictSupersets [Finite V] {H C : DesignHypergraph V}
    (hout : ∀ F ∈ C, F ∉ H) :
    removedBy H C ⊆ C.biUnion (strictSupersets H) := by
  classical
  let := Fintype.ofFinite V
  intro E hE
  obtain ⟨hEH, F, hFC, hFE⟩ := mem_removedBy.mp hE
  rw [Finset.mem_biUnion]
  refine ⟨F, hFC, mem_strictSupersets.mpr ⟨hEH, ?_⟩⟩
  exact Finset.ssubset_iff_subset_ne.mpr ⟨hFE, fun h => hout F hFC (h ▸ hEH)⟩

omit [Fintype V] in
/-- Charging inequality: charge each removed old edge to a replacement edge
which it contains. -/
theorem pWeight_removedBy_le_sum_seed_links [Finite V] {H C : DesignHypergraph V}
    {p : ℝ} (hp : 0 ≤ p) (hout : ∀ F ∈ C, F ∉ H) :
    (removedBy H C).pWeight p ≤
      ∑ F ∈ C, p ^ F.card * (H.strictLink F).pWeight p := by
  classical
  let := Fintype.ofFinite V
  calc
    (removedBy H C).pWeight p ≤
        DesignHypergraph.pWeight (C.biUnion (strictSupersets H)) p :=
      pWeight_mono (removedBy_subset_biUnion_strictSupersets hout) hp
    _ ≤ ∑ F ∈ C, (strictSupersets H F).pWeight p :=
      pWeight_biUnion_le _ _ hp
    _ = ∑ F ∈ C, p ^ F.card * (H.strictLink F).pWeight p := by
      apply Finset.sum_congr rfl
      intro F _
      rw [seed_mul_pWeight_strictLink]

omit [Fintype V] in
/-- If every replacement edge has a low old link, at most half of the
replacement weight is lost by deletion. -/
theorem pWeight_removedBy_le_half_mul [Finite V] {H C : DesignHypergraph V}
    {p : ℝ} (hp : 0 ≤ p) (hout : ∀ F ∈ C, F ∉ H)
    (hlow : ∀ F ∈ C, (H.strictLink F).pWeight p ≤ 1 / 2) :
    (removedBy H C).pWeight p ≤ (1 / 2 : ℝ) * C.pWeight p := by
  classical
  let := Fintype.ofFinite V
  calc
    (removedBy H C).pWeight p ≤
        ∑ F ∈ C, p ^ F.card * (H.strictLink F).pWeight p :=
      pWeight_removedBy_le_sum_seed_links hp hout
    _ ≤ ∑ F ∈ C, p ^ F.card * (1 / 2 : ℝ) := by
      exact Finset.sum_le_sum fun F hF =>
        mul_le_mul_of_nonneg_left (hlow F hF) (pow_nonneg hp _)
    _ = (1 / 2 : ℝ) * C.pWeight p := by
      rw [pWeight, weight, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro F _
      ring

omit [Fintype V] in
/-- Weight decomposition after deleting a subfamily. -/
theorem pWeight_sdiff_add {H D : DesignHypergraph V} (hDH : D ⊆ H) (p : ℝ) :
    (H \ D).pWeight p + D.pWeight p = H.pWeight p := by
  have hinter : H ∩ D = D := by
    exact Finset.inter_eq_right.mpr hDH
  simpa [pWeight, hinter] using
    (weight_sdiff_add_weight_inter H D (fun E : Finset V => p ^ E.card))

omit [Fintype V] in
/-- Abstract gain inequality: all retained old edges and all inserted edges
are present in the next family. -/
theorem pWeight_retained_inserted_le [Finite V] {H D C K : DesignHypergraph V}
    {p : ℝ} (hp : 0 ≤ p) (hDH : D ⊆ H)
    (hkeep : H \ D ⊆ K) (hinsert : C ⊆ K)
    (hdis : Disjoint (H \ D) C) :
    H.pWeight p + C.pWeight p - D.pWeight p ≤ K.pWeight p := by
  classical
  let := Fintype.ofFinite V
  have hunion : (H \ D) ∪ C ⊆ K := by
    intro E hE
    rcases Finset.mem_union.mp hE with hE | hE
    · exact hkeep hE
    · exact hinsert hE
  have hmono := pWeight_mono hunion hp
  rw [pWeight, weight_union hdis] at hmono
  change (H \ D).pWeight p + C.pWeight p ≤ K.pWeight p at hmono
  have hdecomp := pWeight_sdiff_add hDH p
  nlinarith

/-- Vertices which do occur as singleton edges. -/
def forbiddenVertices (H : DesignHypergraph V) : Finset V :=
  Finset.univ.filter fun v => ({v} : Finset V) ∈ H

@[simp] theorem mem_forbiddenVertices {H : DesignHypergraph V} {v : V} :
    v ∈ forbiddenVertices H ↔ ({v} : Finset V) ∈ H := by
  simp [forbiddenVertices]

/-- The singleton layer is the image of the forbidden vertices. -/
theorem layer_one_eq_image_forbiddenVertices (H : DesignHypergraph V) :
    H.layer 1 = (forbiddenVertices H).image fun v => ({v} : Finset V) := by
  ext E
  constructor
  · intro hE
    obtain ⟨hEH, hcard⟩ := mem_layer.mp hE
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [Finset.mem_image]
    exact ⟨v, mem_forbiddenVertices.mpr hEH, rfl⟩
  · intro hE
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hE
    exact mem_layer.mpr ⟨mem_forbiddenVertices.mp hv, by simp⟩

theorem card_layer_one_eq_forbiddenVertices (H : DesignHypergraph V) :
    (H.layer 1).card = (forbiddenVertices H).card := by
  rw [layer_one_eq_image_forbiddenVertices]
  apply Finset.card_image_iff.mpr
  intro v _ w _ h
  simpa using h

/-- Available and forbidden vertices partition the ambient finite type. -/
theorem card_forbidden_add_available (H : DesignHypergraph V) :
    (forbiddenVertices H).card + (availableVertices H).card = Fintype.card V := by
  simpa [forbiddenVertices, availableVertices] using
    (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset V)) (p := fun v => ({v} : Finset V) ∈ H))

/-- Exact weight of the terminal singleton layer. -/
theorem pWeight_layer_one (H : DesignHypergraph V) (p : ℝ) :
    (H.layer 1).pWeight p = p * (forbiddenVertices H).card := by
  rw [pWeight_layer, card_layer_one_eq_forbiddenVertices]
  simp
  ring

omit [Fintype V] in
/-- A hypergraph with no empty edge is the disjoint union of its singleton
layer and its edges of size at least two. -/
theorem layer_one_union_aboveOne [Finite V] {H : DesignHypergraph V}
    (hne : ∀ E ∈ H, E.Nonempty) :
    H.layer 1 ∪ aboveOne H = H := by
  classical
  let := Fintype.ofFinite V
  ext E
  constructor
  · intro hE
    rcases Finset.mem_union.mp hE with hE | hE
    · exact (mem_layer.mp hE).1
    · exact (mem_aboveOne.mp hE).1
  · intro hEH
    have hpos : 0 < E.card := Finset.card_pos.mpr (hne E hEH)
    by_cases hcard : E.card = 1
    · exact Finset.mem_union_left _ (mem_layer.mpr ⟨hEH, hcard⟩)
    · exact Finset.mem_union_right _ (mem_aboveOne.mpr ⟨hEH, by omega⟩)

omit [DecidableEq V] [Fintype V] in
theorem disjoint_layer_one_aboveOne [Finite V] (H : DesignHypergraph V) :
    Disjoint (H.layer 1) (aboveOne H) := by
  classical
  let := Fintype.ofFinite V
  rw [Finset.disjoint_left]
  intro E hE1 hE2
  have hcard1 := (mem_layer.mp hE1).2
  have hcard2 := (mem_aboveOne.mp hE2).2
  omega

/-- Terminal total-weight estimate.  The singleton layer contributes exactly
`p` times the number of forbidden vertices, while the stopping inequality
bounds all remaining edges by `p` times the number of available vertices. -/
theorem terminal_pWeight_le (H : DesignHypergraph V) {p : ℝ} (hp : 0 ≤ p)
    (hne : ∀ E ∈ H, E.Nonempty)
    (hstop : (aboveOne H).pWeight p ≤
      p * (availableVertices H).card) :
    H.pWeight p ≤ p * Fintype.card V := by
  have hdecomp : H.pWeight p =
      (H.layer 1).pWeight p + (aboveOne H).pWeight p := by
    calc
      H.pWeight p = (H.layer 1 ∪ aboveOne H).pWeight p := by
        rw [layer_one_union_aboveOne hne]
      _ = (H.layer 1).pWeight p + (aboveOne H).pWeight p := by
        simpa only [pWeight] using
          (weight_union (disjoint_layer_one_aboveOne H)
            (fun E : Finset V => p ^ E.card))
  have hsingle := pWeight_layer_one H p
  have hcard := card_forbidden_add_available H
  have hcardR : ((forbiddenVertices H).card : ℝ) +
      (availableVertices H).card = Fintype.card V := by exact_mod_cast hcard
  rw [hdecomp, hsingle]
  nlinarith

end ContainerWeight
end Erdos565
end

section
-- LicensedContainers.ContainerSelector
/-
Copyright 2026 The Lean-Proofs Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
# The canonical selector in the finite hypergraph container algorithm

This file formalizes the choice made at a nonterminal state.  The stop test is
exactly

`wₚ(H^{>1}) ≤ p |C(H)|`,

where `C(H)` is the set of vertices not forbidden by a singleton edge.  When
the test fails, weighted incidence double counting produces a legal heavy
singleton seed.  Finite minimization then chooses the least possible layer and
an inclusion-maximal heavy seed in that layer.
-/

open scoped BigOperators

namespace Erdos565
namespace ContainerSelector

open DesignHypergraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Layers in which the algorithm searches for a seed. -/
def activeLayers (s : ℕ) : Finset ℕ := Finset.Icc 2 s

/-- The exact link weight used by the Campos--Samotij algorithm. -/
def linkWeight (p : ℝ) (H : DesignHypergraph V) (a : ℕ) (L : Finset V) : ℝ :=
  ((H.layer a).link L).pWeight p

/-- The exact threshold for a legal seed. -/
noncomputable def threshold (s : ℕ) : ℝ := 1 / (4 * (s : ℝ))

/-- The algorithm stops when the non-singleton part has sufficiently small
weight compared with the available container vertices. -/
def Stop (p : ℝ) (H : DesignHypergraph V) : Prop :=
  H.aboveOne.pWeight p ≤ p * H.containerVertices.card

/-- A heavy layer/seed pair with all structural facts needed to perform one
update. -/
structure Candidate (H : DesignHypergraph V) (p : ℝ) (s : ℕ) where
  layerIndex : ℕ
  seed : Finset V
  two_le_layer : 2 ≤ layerIndex
  layer_le_rank : layerIndex ≤ s
  seed_nonempty : seed.Nonempty
  seed_not_edge : seed ∉ H
  extension : ∃ E ∈ H.layer layerIndex, seed ⊆ E
  heavy : threshold s ≤ linkWeight p H layerIndex seed

/-- The least-layer, inclusion-maximal candidate used by the deterministic
algorithm. -/
structure Choice (H : DesignHypergraph V) (p : ℝ) (s : ℕ) extends Candidate H p s where
  lower_layer : ∀ b, 2 ≤ b → b < layerIndex → ∀ K : Finset V,
    K.Nonempty → K ∉ H → (∃ E ∈ H.layer b, K ⊆ E) →
      linkWeight p H b K < threshold s
  maximal_seed : ∀ K : Finset V, seed ⊂ K → K ∉ H →
    (∃ E ∈ H.layer layerIndex, K ⊆ E) →
      linkWeight p H layerIndex K < threshold s

omit [Fintype V] in
/-- Finite minimization in the layer followed by maximum seed cardinality
produces a least-layer, inclusion-maximal heavy seed. -/
theorem exists_choice_of_candidate [Finite V] {H : DesignHypergraph V} {p : ℝ} {s : ℕ}
    (hex : Nonempty (Candidate H p s)) : Nonempty (Choice H p s) := by
  classical
  let := Fintype.ofFinite V
  let P : ℕ → Prop := fun a => ∃ c : Candidate H p s, c.layerIndex = a
  have hP : ∃ a, P a := by
    obtain ⟨c⟩ := hex
    exact ⟨c.layerIndex, c, rfl⟩
  let a := Nat.find hP
  obtain ⟨c₀, hc₀a⟩ := Nat.find_spec hP
  let seeds : Finset (Finset V) :=
    Finset.univ.filter fun L => ∃ c : Candidate H p s,
      c.layerIndex = a ∧ c.seed = L
  have hseeds : seeds.Nonempty := by
    refine ⟨c₀.seed, ?_⟩
    simp only [seeds, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨c₀, hc₀a, rfl⟩
  obtain ⟨L, hLseed, hLmax⟩ := Finset.exists_max_image seeds Finset.card hseeds
  have hLcand : ∃ c : Candidate H p s,
      c.layerIndex = a ∧ c.seed = L := by
    simpa only [seeds, Finset.mem_filter, Finset.mem_univ, true_and] using hLseed
  obtain ⟨c, hca, hcL⟩ := hLcand
  refine ⟨{
    toCandidate := c
    lower_layer := ?_
    maximal_seed := ?_ }⟩
  · intro b hb2 hba K hKnon hKnot hKext
    by_contra hnotlt
    have hheavy : threshold s ≤ linkWeight p H b K := le_of_not_gt hnotlt
    let d : Candidate H p s := {
      layerIndex := b
      seed := K
      two_le_layer := hb2
      layer_le_rank := (Nat.le_of_lt hba).trans c.layer_le_rank
      seed_nonempty := hKnon
      seed_not_edge := hKnot
      extension := hKext
      heavy := hheavy }
    have hmin₀ := Nat.find_min' hP ⟨d, rfl⟩
    have hmin : c.layerIndex ≤ b := by simpa [a, hca] using hmin₀
    omega
  · intro K hcK hKnot hKext
    by_contra hnotlt
    have hheavy : threshold s ≤ linkWeight p H c.layerIndex K := le_of_not_gt hnotlt
    let d : Candidate H p s := {
      layerIndex := c.layerIndex
      seed := K
      two_le_layer := c.two_le_layer
      layer_le_rank := c.layer_le_rank
      seed_nonempty := c.seed_nonempty.mono hcK.1
      seed_not_edge := hKnot
      extension := hKext
      heavy := hheavy }
    have hKseed : K ∈ seeds := by
      simp only [seeds, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨d, hca, rfl⟩
    have hcardleL : K.card ≤ L.card := hLmax K hKseed
    have hcardle : K.card ≤ c.seed.card := by simpa [hcL] using hcardleL
    have hcardlt := Finset.card_lt_card hcK
    omega

@[simp] theorem mem_activeLayers {s a : ℕ} :
    a ∈ activeLayers s ↔ 2 ≤ a ∧ a ≤ s := by
  simp [activeLayers]

theorem activeLayers_subset_range_succ (s : ℕ) :
    activeLayers s ⊆ Finset.range (s + 1) := by
  intro a ha
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_activeLayers.mp ha).2)

theorem card_activeLayers_le_succ (s : ℕ) :
    (activeLayers s).card ≤ s + 1 := by
  exact (Finset.card_le_card (activeLayers_subset_range_succ s)) |>.trans_eq
    (by simp)

omit [Fintype V] in
/-- Every non-singleton edge of a rank-`s` family belongs to one of the active
uniform layers. -/
theorem aboveOne_subset_biUnion_layers [Finite V] {H : DesignHypergraph V} {s : ℕ}
    (hbounded : H.IsBounded s) :
    H.aboveOne ⊆ (activeLayers s).biUnion H.layer := by
  classical
  let := Fintype.ofFinite V
  intro E hE
  obtain ⟨hEH, htwo⟩ := mem_aboveOne.mp hE
  rw [Finset.mem_biUnion]
  exact ⟨E.card, mem_activeLayers.mpr ⟨htwo, hbounded E hEH⟩,
    mem_layer.mpr ⟨hEH, rfl⟩⟩

/-- A vertex outside the current container cannot occur in an active-layer
edge of an antichain. -/
theorem strictLink_layer_eq_empty_of_not_mem_container {H : DesignHypergraph V}
    (hanti : H.IsAntichain) {a : ℕ} (ha : 2 ≤ a) {v : V}
    (hv : v ∉ H.containerVertices) :
    (H.layer a).strictLink {v} = ∅ := by
  ext F
  simp only [Finset.notMem_empty, iff_false]
  intro hF
  obtain ⟨_, E, hE, hvE, -⟩ := mem_strictLink.mp hF
  have hsv : ({v} : Finset V) ∈ H := by
    simpa [containerVertices] using hv
  have hEq : ({v} : Finset V) = E := hanti hsv (mem_layer.mp hE).1 hvE
  have hcard : E.card = 1 := by simp [← hEq]
  have haEq : E.card = a := (mem_layer.mp hE).2
  omega

theorem linkWeight_eq_zero_of_not_mem_container {H : DesignHypergraph V}
    (hanti : H.IsAntichain) {p : ℝ} {s a : ℕ} (ha : a ∈ activeLayers s)
    {v : V} (hv : v ∉ H.containerVertices) :
    linkWeight p H a {v} = 0 := by
  have hcard : ({v} : Finset V).card < a := by
    simp only [Finset.card_singleton]
    exact (mem_activeLayers.mp ha).1
  rw [linkWeight, ← ContainerWeight.strictLink_layer_eq_link_of_card_lt hcard,
    strictLink_layer_eq_empty_of_not_mem_container hanti (mem_activeLayers.mp ha).1 hv]
  exact pWeight_empty p

omit [DecidableEq V] [Fintype V] in
theorem aboveOne_pWeight_le_sum_layers [Finite V] {H : DesignHypergraph V} {s : ℕ}
    (hbounded : H.IsBounded s) {p : ℝ} (hp : 0 ≤ p) :
    H.aboveOne.pWeight p ≤
      ∑ a ∈ activeLayers s, (H.layer a).pWeight p := by
  classical
  let := Fintype.ofFinite V
  calc
    H.aboveOne.pWeight p ≤
        DesignHypergraph.pWeight ((activeLayers s).biUnion H.layer) p :=
      pWeight_mono (aboveOne_subset_biUnion_layers hbounded) hp
    _ ≤ ∑ a ∈ activeLayers s, (H.layer a).pWeight p :=
      ContainerWeight.pWeight_biUnion_le _ _ hp

omit [DecidableEq V] [Fintype V] in
theorem sum_layers_le_weighted_sum (H : DesignHypergraph V) (s : ℕ) {p : ℝ}
    (hp : 0 ≤ p) :
    ∑ a ∈ activeLayers s, (H.layer a).pWeight p ≤
      ∑ a ∈ activeLayers s, (a : ℝ) * (H.layer a).pWeight p := by
  classical
  apply Finset.sum_le_sum
  intro a ha
  have hnonneg := (H.layer a).pWeight_nonneg hp
  have haR : (1 : ℝ) ≤ a := by
    exact_mod_cast (show 1 ≤ a from (mem_activeLayers.mp ha).1.trans' (by omega))
  nlinarith

theorem weighted_sum_eq_incidence (H : DesignHypergraph V) (s : ℕ) (p : ℝ) :
    ∑ a ∈ activeLayers s, (a : ℝ) * (H.layer a).pWeight p =
      ∑ v : V, p * ∑ a ∈ activeLayers s, linkWeight p H a {v} := by
  calc
    ∑ a ∈ activeLayers s, (a : ℝ) * (H.layer a).pWeight p =
        ∑ a ∈ activeLayers s, ∑ v : V, p * linkWeight p H a {v} := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [← ContainerWeight.sum_singleton_strictLink_pWeight_layer H a
        (mem_activeLayers.mp ha).1 p]
      apply Finset.sum_congr rfl
      intro v _
      have hcard : ({v} : Finset V).card < a := by
        simp only [Finset.card_singleton]
        exact (mem_activeLayers.mp ha).1
      rw [ContainerWeight.strictLink_layer_eq_link_of_card_lt hcard]
      rfl
    _ = ∑ v : V, ∑ a ∈ activeLayers s, p * linkWeight p H a {v} := by
      rw [Finset.sum_comm]
    _ = ∑ v : V, p * ∑ a ∈ activeLayers s, linkWeight p H a {v} := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.mul_sum]

theorem incidence_eq_container_sum {H : DesignHypergraph V} (hanti : H.IsAntichain)
    (s : ℕ) (p : ℝ) :
    (∑ v : V, p * ∑ a ∈ activeLayers s, linkWeight p H a {v}) =
      ∑ v ∈ H.containerVertices,
        p * ∑ a ∈ activeLayers s, linkWeight p H a {v} := by
  symm
  apply Finset.sum_subset (Finset.subset_univ H.containerVertices)
  intro v _ hv
  have hzero : ∀ a ∈ activeLayers s, linkWeight p H a {v} = 0 :=
    fun a ha => linkWeight_eq_zero_of_not_mem_container hanti ha hv
  have hsum : ∑ a ∈ activeLayers s, linkWeight p H a {v} = 0 := by
    exact Finset.sum_eq_zero hzero
  rw [hsum, mul_zero]

theorem card_activeLayers_cast_div_le_one {s : ℕ} (hs : 0 < s) :
    ((activeLayers s).card : ℝ) * (1 / ((s : ℝ) + 1)) ≤ 1 := by
  have hcard := card_activeLayers_le_succ s
  have hcast : ((activeLayers s).card : ℝ) ≤ (s : ℝ) + 1 := by
    exact_mod_cast hcard
  have hpos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  calc
    ((activeLayers s).card : ℝ) * (1 / ((s : ℝ) + 1)) ≤
        ((s : ℝ) + 1) * (1 / ((s : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right hcast (by positivity)
    _ = 1 := by simp [one_div, hpos.ne']

theorem threshold_le_succ_recip {s : ℕ} (hs : 0 < s) :
    threshold s ≤ 1 / ((s : ℝ) + 1) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hsOne : (1 : ℝ) ≤ s := by exact_mod_cast hs
  rw [threshold]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

/-- Failure of the exact stopping test produces a legal heavy singleton seed.

The proof preserves the quantitative argument: total weighted singleton-link
incidence dominates `wₚ(H^{>1})`; vertices outside the container contribute
zero; averaging first over container vertices and then over at most `s + 1`
active layers gives a link heavier than `1/(s+1)`, hence heavier than the
required `1/(4s)` threshold. -/
theorem exists_candidate_of_not_stop {H : DesignHypergraph V} {p : ℝ} {s : ℕ}
    (hs : 0 < s) (hp : 0 < p) (hanti : H.IsAntichain)
    (hbounded : H.IsBounded s) (hstop : ¬ Stop p H) :
    Nonempty (Candidate H p s) := by
  classical
  have hfailed : p * (H.containerVertices.card : ℝ) < H.aboveOne.pWeight p := by
    simpa [Stop] using lt_of_not_ge hstop
  have htotal : p * (H.containerVertices.card : ℝ) <
      ∑ v ∈ H.containerVertices,
        p * ∑ a ∈ activeLayers s, linkWeight p H a {v} := by
    calc
      p * (H.containerVertices.card : ℝ) < H.aboveOne.pWeight p := hfailed
      _ ≤ ∑ a ∈ activeLayers s, (H.layer a).pWeight p :=
        aboveOne_pWeight_le_sum_layers hbounded hp.le
      _ ≤ ∑ a ∈ activeLayers s, (a : ℝ) * (H.layer a).pWeight p :=
        sum_layers_le_weighted_sum H s hp.le
      _ = ∑ v : V, p * ∑ a ∈ activeLayers s, linkWeight p H a {v} :=
        weighted_sum_eq_incidence H s p
      _ = ∑ v ∈ H.containerVertices,
          p * ∑ a ∈ activeLayers s, linkWeight p H a {v} :=
        incidence_eq_container_sum hanti s p
  have havg : (H.containerVertices.card : ℝ) <
      ∑ v ∈ H.containerVertices,
        ∑ a ∈ activeLayers s, linkWeight p H a {v} := by
    rw [← Finset.mul_sum] at htotal
    nlinarith
  have hvsum : ∃ v ∈ H.containerVertices,
      1 < ∑ a ∈ activeLayers s, linkWeight p H a {v} := by
    have : (∑ _v ∈ H.containerVertices, (1 : ℝ)) <
        ∑ v ∈ H.containerVertices,
          ∑ a ∈ activeLayers s, linkWeight p H a {v} := by
      simpa using havg
    exact Finset.exists_lt_of_sum_lt this
  obtain ⟨v, hvC, hvsum⟩ := hvsum
  have hbenchmark :
      ∑ _a ∈ activeLayers s, (1 / ((s : ℝ) + 1)) <
        ∑ a ∈ activeLayers s, linkWeight p H a {v} := by
    have hconst : ∑ _a ∈ activeLayers s, (1 / ((s : ℝ) + 1)) ≤ 1 := by
      simpa using card_activeLayers_cast_div_le_one hs
    exact hconst.trans_lt hvsum
  obtain ⟨a, ha, haheavy⟩ := Finset.exists_lt_of_sum_lt hbenchmark
  have hlinkpos : 0 < linkWeight p H a {v} := by
    have : (0 : ℝ) < 1 / ((s : ℝ) + 1) := by positivity
    exact this.trans haheavy
  have hlinknonempty : ((H.layer a).link {v}).Nonempty := by
    by_contra hempty
    have heq : (H.layer a).link {v} = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
    rw [linkWeight, heq, pWeight_empty] at hlinkpos
    exact lt_irrefl 0 hlinkpos
  obtain ⟨F, hF⟩ := hlinknonempty
  obtain ⟨E, hE, hvE, -⟩ := mem_link.mp hF
  refine ⟨{
    layerIndex := a
    seed := {v}
    two_le_layer := (mem_activeLayers.mp ha).1
    layer_le_rank := (mem_activeLayers.mp ha).2
    seed_nonempty := by simp
    seed_not_edge := mem_containerVertices.mp hvC
    extension := ⟨E, hE, hvE⟩
    heavy := (threshold_le_succ_recip hs).trans haheavy.le }⟩

theorem exists_choice_of_not_stop {H : DesignHypergraph V} {p : ℝ} {s : ℕ}
    (hs : 0 < s) (hp : 0 < p) (hanti : H.IsAntichain)
    (hbounded : H.IsBounded s) (hstop : ¬ Stop p H) :
    Nonempty (Choice H p s) :=
  exists_choice_of_candidate
    (exists_candidate_of_not_stop hs hp hanti hbounded hstop)

/-- A canonical family-dependent selector.  Its output depends only on `H`,
not on the independent set whose membership determines the branch. -/
structure Selector (p : ℝ) (s : ℕ) where
  choose : ∀ H : DesignHypergraph V, H.IsAntichain → H.IsBounded s → ¬ Stop p H →
    Choice H p s

/- ## Preservation of the low-link invariant -/

/-- Every proper lower-rank nonempty seed has small link weight. -/
def LowLinks (H : DesignHypergraph V) (p : ℝ) (s : ℕ) : Prop :=
  ∀ a, a < s → ∀ L : Finset V, L.Nonempty → L.card < a →
    linkWeight p H a L ≤ 1 / (2 * (s : ℝ))

/-- Every layer of an update is contained in the union of the corresponding
old and inserted layers. -/
theorem layer_update_subset_union (H C : DesignHypergraph V) (a : ℕ) :
    (H.update C).layer a ⊆ H.layer a ∪ C.layer a := by
  intro E hE
  obtain ⟨hEup, hcard⟩ := mem_layer.mp hE
  rcases mem_update.mp hEup with hEold | hEC
  · exact Finset.mem_union_left _ (mem_layer.mpr ⟨hEold.1, hcard⟩)
  · exact Finset.mem_union_right _ (mem_layer.mpr ⟨hEC, hcard⟩)

theorem link_layer_update_subset_union (H C : DesignHypergraph V) (a : ℕ)
    (L : Finset V) :
    ((H.update C).layer a).link L ⊆
      (H.layer a).link L ∪ (C.layer a).link L := by
  intro F hF
  obtain ⟨E, hE, hLE, hdiff⟩ := mem_link.mp hF
  rcases layer_update_subset_union H C a hE |> Finset.mem_union.mp with hEH | hEC
  · exact Finset.mem_union_left _ (mem_link.mpr ⟨E, hEH, hLE, hdiff⟩)
  · exact Finset.mem_union_right _ (mem_link.mpr ⟨E, hEC, hLE, hdiff⟩)

theorem linkWeight_update_le_add (H C : DesignHypergraph V) (a : ℕ) (L : Finset V)
    {p : ℝ} (hp : 0 ≤ p) :
    linkWeight p (H.update C) a L ≤
      linkWeight p H a L + linkWeight p C a L := by
  calc
    linkWeight p (H.update C) a L ≤
        DesignHypergraph.pWeight ((H.layer a).link L ∪ (C.layer a).link L) p :=
      pWeight_mono (link_layer_update_subset_union H C a L) hp
    _ ≤ linkWeight p H a L + linkWeight p C a L :=
      ContainerWeight.pWeight_union_le _ _ hp

omit [DecidableEq V] [Fintype V] in
theorem layer_eq_empty_of_uniform_of_ne {C : DesignHypergraph V} {u a : ℕ}
    (hC : C.IsUniform u) (hau : a ≠ u) : C.layer a = ∅ := by
  classical
  ext E
  simp only [mem_layer, Finset.notMem_empty, iff_false]
  rintro ⟨hEC, hcard⟩
  exact hau (hcard ▸ hC E hEC)

omit [Fintype V] in
theorem linkWeight_layer_eq_zero_of_uniform_of_ne [Finite V] {C : DesignHypergraph V} {u a : ℕ}
    (hC : C.IsUniform u) (hau : a ≠ u) (p : ℝ) (L : Finset V) :
    linkWeight p C a L = 0 := by
  classical
  let := Fintype.ofFinite V
  rw [linkWeight, layer_eq_empty_of_uniform_of_ne hC hau]
  have hlink : (∅ : DesignHypergraph V).link L = ∅ := by
    ext E
    simp [DesignHypergraph.link]
  rw [hlink, pWeight_empty]

theorem linkWeight_update_le_old_of_uniform_of_ne {H C : DesignHypergraph V}
    {u a : ℕ} (hC : C.IsUniform u) (hau : a ≠ u) {p : ℝ}
    (hp : 0 ≤ p) (L : Finset V) :
    linkWeight p (H.update C) a L ≤ linkWeight p H a L := by
  have h := linkWeight_update_le_add H C a L hp
  rw [linkWeight_layer_eq_zero_of_uniform_of_ne hC hau p L, add_zero] at h
  exact h

omit [Fintype V] in
theorem Choice.old_link_lt_threshold {H : DesignHypergraph V} {p : ℝ} {s : ℕ}
    (choice : Choice H p s) (hanti : H.IsAntichain) (hs : 0 < s)
    {b : ℕ} (hb : b < choice.layerIndex) {K : Finset V}
    (hK : K.Nonempty) (hKb : K.card < b) :
    linkWeight p H b K < threshold s := by
  have hb2 : 2 ≤ b := by
    have hKpos : 0 < K.card := Finset.card_pos.mpr hK
    omega
  by_cases hlink : ((H.layer b).link K).Nonempty
  · obtain ⟨F, hF⟩ := hlink
    obtain ⟨E, hE, hKE, -⟩ := mem_link.mp hF
    have hne : K ≠ E := by
      intro hEq
      have hcardE : E.card = b := (mem_layer.mp hE).2
      subst E
      omega
    have hproper : K ⊂ E := Finset.ssubset_iff_subset_ne.mpr ⟨hKE, hne⟩
    have hKnot : K ∉ H := by
      intro hKH
      exact hne (hanti hKH (mem_layer.mp hE).1 hKE)
    exact choice.lower_layer b hb2 hb K hK hKnot ⟨E, hE, hKE⟩
  · have heq : (H.layer b).link K = ∅ := Finset.not_nonempty_iff_eq_empty.mp hlink
    rw [linkWeight, heq, pWeight_empty]
    rw [threshold]
    positivity

omit [DecidableEq V] [Fintype V] in
/-- The singleton rejection family is uniform of rank equal to the seed size. -/
theorem singleton_isUniform (L : Finset V) :
    ({L} : DesignHypergraph V).IsUniform L.card := by
  intro E hE
  have hEq : E = L := Finset.mem_singleton.mp hE
  subst E
  rfl

omit [Fintype V] in
/-- Link weight inside a singleton replacement is at most `p` below its
uniform rank. -/
theorem linkWeight_singleton_le_p [Finite V] {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {L K : Finset V} (hKcard : K.card < L.card) :
    linkWeight p ({L} : DesignHypergraph V) L.card K ≤ p := by
  classical
  let := Fintype.ofFinite V
  have hlayer : ({L} : DesignHypergraph V).layer L.card = {L} :=
    (isUniform_iff_layer_eq ({L} : DesignHypergraph V) L.card).mp (singleton_isUniform L)
  by_cases hKL : K ⊆ L
  · rw [linkWeight, hlayer, link_singleton_of_subset hKL, pWeight, weight]
    simp only [Finset.sum_singleton]
    rw [Finset.card_sdiff_of_subset hKL]
    have hone : 1 ≤ L.card - K.card := by omega
    simpa using (pow_le_pow_of_le_one hp hp1 hone)
  · rw [linkWeight, hlayer, link_singleton_of_not_subset hKL, pWeight_empty]
    exact hp

theorem two_threshold_eq {s : ℕ} :
    threshold s + threshold s = 1 / (2 * (s : ℝ)) := by
  rw [threshold]
  ring

/-- Rejecting the selected seed preserves all low-link bounds. -/
theorem lowLinks_update_reject {H : DesignHypergraph V} {p : ℝ} {s : ℕ}
    (hs : 0 < s) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hpThreshold : p ≤ threshold s)
    (hanti : H.IsAntichain) (hlow : LowLinks H p s) (choice : Choice H p s) :
    LowLinks (H.update ({choice.seed} : DesignHypergraph V)) p s := by
  intro b hbs K hK hKb
  let u := choice.seed.card
  have hCu : ({choice.seed} : DesignHypergraph V).IsUniform u := singleton_isUniform choice.seed
  have hseedlt : choice.seed.card < choice.layerIndex :=
    seed_card_lt_layer choice.extension choice.seed_not_edge
  by_cases hbu : b = u
  · subst b
    have hold : linkWeight p H u K < threshold s :=
      choice.old_link_lt_threshold hanti hs hseedlt hK hKb
    have hnew : linkWeight p ({choice.seed} : DesignHypergraph V) u K ≤ threshold s :=
      (linkWeight_singleton_le_p hp hp1 hKb).trans hpThreshold
    have hup := linkWeight_update_le_add H ({choice.seed} : DesignHypergraph V) u K hp
    have hstrict :
        linkWeight p (H.update ({choice.seed} : DesignHypergraph V)) u K <
          1 / (2 * (s : ℝ)) := by
      calc
        linkWeight p (H.update ({choice.seed} : DesignHypergraph V)) u K ≤
            linkWeight p H u K + linkWeight p ({choice.seed} : DesignHypergraph V) u K := hup
        _ < threshold s + threshold s := add_lt_add_of_lt_of_le hold hnew
        _ = 1 / (2 * (s : ℝ)) := two_threshold_eq
    exact hstrict.le
  · exact (linkWeight_update_le_old_of_uniform_of_ne hCu hbu hp K).trans
      (hlow b hbs K hK hKb)

omit [Fintype V] in
/-- The accepting replacement has the expected lower uniform rank. -/
theorem acceptReplacement_isUniform [Finite V] {H : DesignHypergraph V} {p : ℝ} {s : ℕ}
    (choice : Choice H p s) :
    ((H.layer choice.layerIndex).link choice.seed).IsUniform
      (choice.layerIndex - choice.seed.card) := by
  classical
  let := Fintype.ofFinite V
  exact
    link_layer_isUniform H choice.layerIndex choice.seed

omit [Fintype V] in
/-- Maximality of the chosen seed controls every lower link inside the
accepting replacement. -/
theorem Choice.accept_link_lt_threshold [Finite V] {H : DesignHypergraph V} {p : ℝ} {s : ℕ}
    (choice : Choice H p s) (hanti : H.IsAntichain) (hs : 0 < s)
    {K : Finset V} (hK : K.Nonempty)
    (hKcard : K.card < choice.layerIndex - choice.seed.card) :
    linkWeight p ((H.layer choice.layerIndex).link choice.seed)
      (choice.layerIndex - choice.seed.card) K < threshold s := by
  classical
  let := Fintype.ofFinite V
  let C := (H.layer choice.layerIndex).link choice.seed
  let u := choice.layerIndex - choice.seed.card
  have hCu : C.IsUniform u := acceptReplacement_isUniform choice
  have hlayer : C.layer u = C := (isUniform_iff_layer_eq C u).mp hCu
  change linkWeight p C u K < threshold s
  by_cases hlink : (C.layer u).link K |>.Nonempty
  · obtain ⟨F, hF⟩ := hlink
    obtain ⟨G, hG, hKG, -⟩ := mem_link.mp hF
    have hGC : G ∈ C := hlayer ▸ hG
    obtain ⟨E, hE, hseedE, hdiff⟩ := mem_link.mp hGC
    have hGdis : Disjoint G choice.seed := link_edge_disjoint hGC
    have hdis : Disjoint choice.seed K := by
      rw [Finset.disjoint_left]
      intro x hxseed hxK
      exact (Finset.disjoint_left.mp hGdis) (hKG hxK) hxseed
    have hseedUnion : choice.seed ⊂ choice.seed ∪ K := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
      intro heq
      have hKsub : K ⊆ choice.seed := by
        intro x hxK
        exact heq ▸ Finset.mem_union_right choice.seed hxK
      obtain ⟨x, hxK⟩ := hK
      exact (Finset.disjoint_left.mp hdis) (hKsub hxK) hxK
    have hUnionE : choice.seed ∪ K ⊆ E := by
      apply Finset.union_subset hseedE
      exact hKG.trans (hdiff ▸ Finset.sdiff_subset)
    have hseedle : choice.seed.card ≤ choice.layerIndex := by
      exact (seed_card_lt_layer choice.extension choice.seed_not_edge).le
    have hUnionCard : (choice.seed ∪ K).card < choice.layerIndex := by
      rw [Finset.card_union_of_disjoint hdis]
      omega
    have hUnionNe : choice.seed ∪ K ≠ E := by
      intro heq
      have hEcard : E.card = choice.layerIndex := (mem_layer.mp hE).2
      rw [heq, hEcard] at hUnionCard
      exact (lt_irrefl _ hUnionCard)
    have hUnionNot : choice.seed ∪ K ∉ H := by
      intro hmem
      exact hUnionNe (hanti hmem (mem_layer.mp hE).1 hUnionE)
    have hmax := choice.maximal_seed (choice.seed ∪ K) hseedUnion hUnionNot
      ⟨E, hE, hUnionE⟩
    rw [linkWeight, hlayer]
    change (((H.layer choice.layerIndex).link choice.seed).link K).pWeight p < threshold s
    rw [link_link_of_disjoint (H.layer choice.layerIndex) hdis]
    exact hmax
  · have heq : (C.layer u).link K = ∅ := Finset.not_nonempty_iff_eq_empty.mp hlink
    rw [linkWeight, heq, pWeight_empty]
    rw [threshold]
    positivity

/-- Accepting the selected seed preserves all low-link bounds. -/
theorem lowLinks_update_accept {H : DesignHypergraph V} {p : ℝ} {s : ℕ}
    (hs : 0 < s) (hp : 0 ≤ p) (hanti : H.IsAntichain)
    (hlow : LowLinks H p s) (choice : Choice H p s) :
    LowLinks
      (H.update ((H.layer choice.layerIndex).link choice.seed)) p s := by
  intro b hbs K hK hKb
  let C := (H.layer choice.layerIndex).link choice.seed
  let u := choice.layerIndex - choice.seed.card
  have hCu : C.IsUniform u := acceptReplacement_isUniform choice
  have hseedlt : choice.seed.card < choice.layerIndex :=
    seed_card_lt_layer choice.extension choice.seed_not_edge
  have hult : u < choice.layerIndex := by
    dsimp [u]
    have hpos : 0 < choice.seed.card := Finset.card_pos.mpr choice.seed_nonempty
    omega
  by_cases hbu : b = u
  · subst b
    have hold : linkWeight p H u K < threshold s :=
      choice.old_link_lt_threshold hanti hs hult hK hKb
    have hnew : linkWeight p C u K < threshold s := by
      exact choice.accept_link_lt_threshold hanti hs hK hKb
    have hup := linkWeight_update_le_add H C u K hp
    have hstrict :
        linkWeight p (H.update ((H.layer choice.layerIndex).link choice.seed)) u K <
          1 / (2 * (s : ℝ)) := by
      calc
        linkWeight p (H.update ((H.layer choice.layerIndex).link choice.seed)) u K =
            linkWeight p (H.update C) u K := rfl
        _ ≤ linkWeight p H u K + linkWeight p C u K := hup
        _ < threshold s + threshold s := add_lt_add hold hnew
        _ = 1 / (2 * (s : ℝ)) := two_threshold_eq
    exact hstrict.le
  · exact (linkWeight_update_le_old_of_uniform_of_ne hCu hbu hp K).trans
      (hlow b hbs K hK hKb)

end ContainerSelector
end Erdos565
end

section
-- LicensedContainers.ContainerFuel
/-
Copyright 2026 The Lean-Proofs Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/


/-
# Fuel for finite container algorithms

Container algorithms repeatedly replace a hypergraph by one whose generated
up-set is strictly larger.  This file packages the elementary termination
argument independently of the particular choice of the next round.

The main theorem, `terminal_run_upClosure`, applies to an arbitrary state type.
The state need not itself be finite: it is enough to attach a hypergraph on a
fixed finite vertex type to every state.  Since an up-set is a subfamily of the
`2 ^ |V|` subsets of `V`, no execution can make more than that many strict
increases without reaching a terminal state.
-/


namespace Erdos565
namespace ContainerFuel

/-- Run `next` until `terminal` becomes true, or until the supplied fuel is
exhausted.  A terminal state is fixed rather than updated. -/
def run {State : Type*} (terminal : State → Prop) [DecidablePred terminal]
    (next : State → State) : ℕ → State → State
  | 0, state => state
  | fuel + 1, state =>
      if terminal state then state else run terminal next fuel (next state)

@[simp] theorem run_zero {State : Type*} (terminal : State → Prop)
    [DecidablePred terminal] (next : State → State) (state : State) :
    run terminal next 0 state = state := rfl

@[simp] theorem run_succ_of_terminal {State : Type*} (terminal : State → Prop)
    [DecidablePred terminal] (next : State → State) {fuel : ℕ} {state : State}
    (hstate : terminal state) :
    run terminal next (fuel + 1) state = state := by
  simp [run, hstate]

@[simp] theorem run_succ_of_not_terminal {State : Type*} (terminal : State → Prop)
    [DecidablePred terminal] (next : State → State) {fuel : ℕ} {state : State}
    (hstate : ¬ terminal state) :
    run terminal next (fuel + 1) state = run terminal next fuel (next state) := by
  simp [run, hstate]

/-- If the final state of a run of length `fuel` is still nonterminal, then a
natural-valued rank which strictly increases at every nonterminal step has
increased by at least `fuel`.

This formulation is useful because it neither assumes that the state space is
finite nor records an execution trace. -/
theorem rank_add_fuel_le_of_not_terminal_run {State : Type*}
    (terminal : State → Prop) [DecidablePred terminal] (next : State → State)
    (rank : State → ℕ)
    (rank_strict : ∀ state, ¬ terminal state → rank state < rank (next state)) :
    ∀ {fuel : ℕ} {state : State},
      ¬ terminal (run terminal next fuel state) →
        rank state + fuel ≤ rank (run terminal next fuel state) := by
  intro fuel
  induction fuel with
  | zero =>
      intro state _
      simp
  | succ fuel ih =>
      intro state hfinal
      by_cases hstate : terminal state
      · rw [run_succ_of_terminal terminal next hstate] at hfinal
        exact False.elim (hfinal hstate)
      · rw [run_succ_of_not_terminal terminal next hstate] at hfinal ⊢
        have hstep := rank_strict state hstate
        have htail := ih hfinal
        omega

/-- A strictly increasing bounded natural rank forces `run` to terminate after
`bound + 1` rounds.  The extra one makes the statement independent of the
initial rank (which may be zero). -/
theorem terminal_run_of_strict_bounded_rank {State : Type*}
    (terminal : State → Prop) [DecidablePred terminal] (next : State → State)
    (rank : State → ℕ) (bound : ℕ)
    (rank_le : ∀ state, rank state ≤ bound)
    (rank_strict : ∀ state, ¬ terminal state → rank state < rank (next state))
    (state : State) : terminal (run terminal next (bound + 1) state) := by
  by_contra hfinal
  have hgrowth := rank_add_fuel_le_of_not_terminal_run terminal next rank
    rank_strict hfinal
  have hbound := rank_le (run terminal next (bound + 1) state)
  omega

variable {V State : Type*} [Fintype V] [DecidableEq V]

/-- The generated up-set of every hypergraph on `V` has at most `2 ^ |V|`
members. -/
theorem upClosure_card_le_two_pow (H : DesignHypergraph V) :
    H.upClosure.card ≤ 2 ^ Fintype.card V := by
  have hfilter : H.upClosure.card ≤ ((Finset.univ : Finset V).powerset).card := by
    rw [DesignHypergraph.upClosure]
    exact Finset.card_filter_le _ _
  simpa using hfilter

/-- DesignHypergraph-specialized fuel theorem.  If each nonterminal transition
strictly increases the cardinality of the generated up-set, the state reached
with fuel `2 ^ |V| + 1` is terminal. -/
theorem terminal_run_upClosure (terminal : State → Prop) [DecidablePred terminal]
    (next : State → State) (family : State → DesignHypergraph V)
    (upClosure_strict : ∀ state, ¬ terminal state →
      (family state).upClosure.card < (family (next state)).upClosure.card)
    (state : State) :
    terminal (run terminal next (2 ^ Fintype.card V + 1) state) := by
  exact terminal_run_of_strict_bounded_rank terminal next
    (fun state => (family state).upClosure.card) (2 ^ Fintype.card V)
    (fun state => upClosure_card_le_two_pow (family state)) upClosure_strict state

end ContainerFuel
end Erdos565
end

section
-- JSP539.ContainerPotential
/-
Copyright 2026 JSP539 formalization contributors.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy at http://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software distributed
under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
CONDITIONS OF ANY KIND, either express or implied.
-/

/-
# The potential of the finite container algorithm

An independent implementation of the charging argument in Campos--Samotij,
“Towards an optimal hypergraph container lemma”, Section 3, Lemmas 3.7--3.10,
https://arxiv.org/abs/2408.06617 . The existing Apache-2.0 elementary helpers
are reused with their original attribution. Status: pinned execution records are in VERIFICATION.md.
-/

open scoped BigOperators

namespace JSP539.ContainerCore

open Erdos565 Erdos565.DesignHypergraph Erdos565.ContainerSelector

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The weight charged by an accepting query. -/
noncomputable def potential (H : DesignHypergraph V) (p : ℝ) (r : ℕ) : ℝ :=
  (ContainerWeight.belowRank H r).pWeight p

lemma parameter_bounds {r : ℕ} {p : ℝ} (hr : 0 < r)
    (hp : p ≤ 1 / (8 * (r : ℝ) ^ 2)) : p ≤ 1 ∧ p ≤ threshold r := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hden : (0 : ℝ) < 8 * (r : ℝ) ^ 2 := by positivity
  constructor
  · exact hp.trans (by
      apply (div_le_iff₀ hden).2
      nlinarith [sq_nonneg ((r : ℝ) - 1)])
  · apply hp.trans
    rw [threshold]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith

omit [Fintype V] in
lemma strictLink_layer_empty_of_card_le (H : DesignHypergraph V) {a : ℕ}
    {L : Finset V} (hcard : a ≤ L.card) : (H.layer a).strictLink L = ∅ := by
  ext F
  simp only [Finset.notMem_empty, iff_false]
  intro hF
  obtain ⟨hne, E, hE, hLE, hEF⟩ := mem_strictLink.mp hF
  have hEc := (mem_layer.mp hE).2
  have heq : L = E := Finset.eq_of_subset_of_card_le hLE (by omega)
  subst E
  simp only [Finset.sdiff_self] at hEF
  exact hne hEF.symm

lemma lowLinks_strict_below {H : DesignHypergraph V} {p : ℝ} {r : ℕ}
    (hr : 0 < r) (hp : 0 ≤ p) (hlow : LowLinks H p r)
    {L : Finset V} (hL : L.Nonempty) :
    ((ContainerWeight.belowRank H r).strictLink L).pWeight p ≤ 1 / 2 := by
  apply ContainerWeight.pWeight_strictLink_belowRank_le_half H L hr hp
  intro a ha
  by_cases hLa : L.card < a
  · rw [ContainerWeight.strictLink_layer_eq_link_of_card_lt hLa]
    exact hlow a (Finset.mem_range.mp ha) L hL hLa
  · rw [strictLink_layer_empty_of_card_le H (Nat.le_of_not_gt hLa), pWeight_empty]
    positivity

/-- At most half the inserted weight is spent deleting old edges. -/
lemma update_potential_gain {H F : DesignHypergraph V} {p : ℝ} {r : ℕ}
    (hr : 0 < r) (hp : 0 ≤ p) (hlow : LowLinks H p r)
    (hne : F.HasNonemptyEdges)
    (hout : ∀ E ∈ F, E ∉ H.upClosure)
    (hrank : ∀ E ∈ F, E.card < r) :
    potential H p r + (1 / 2 : ℝ) * F.pWeight p ≤
      potential (H.update F) p r := by
  let B := ContainerWeight.belowRank H r
  let D := ContainerWeight.removedBy B F
  let K := ContainerWeight.belowRank (H.update F) r
  have hDB : D ⊆ B := by
    intro E hE
    exact (ContainerWeight.mem_removedBy.mp hE).1
  have hkeep : B \ D ⊆ K := by
    intro E hE
    obtain ⟨hEB, hED⟩ := Finset.mem_sdiff.mp hE
    obtain ⟨hEH, hEr⟩ := ContainerWeight.mem_belowRank.mp hEB
    refine ContainerWeight.mem_belowRank.mpr ⟨mem_update.mpr (Or.inl ⟨hEH, ?_⟩), hEr⟩
    intro hEF
    exact hED (ContainerWeight.mem_removedBy.mpr ⟨hEB, mem_upClosure.mp hEF⟩)
  have hinsert : F ⊆ K := by
    intro E hE
    exact ContainerWeight.mem_belowRank.mpr
      ⟨mem_update.mpr (Or.inr hE), hrank E hE⟩
  have houtB : ∀ E ∈ F, E ∉ B := by
    intro E hEF hEB
    exact hout E hEF (subset_upClosure H (ContainerWeight.mem_belowRank.mp hEB).1)
  have hdis : Disjoint (B \ D) F := by
    rw [Finset.disjoint_left]
    intro E hEB hEF
    exact houtB E hEF (Finset.mem_sdiff.mp hEB).1
  have hremoved : D.pWeight p ≤ (1 / 2 : ℝ) * F.pWeight p := by
    apply ContainerWeight.pWeight_removedBy_le_half_mul hp houtB
    intro E hEF
    exact lowLinks_strict_below hr hp hlow (hne hEF)
  have hbase := ContainerWeight.pWeight_retained_inserted_le
    hp hDB hkeep hinsert hdis
  change B.pWeight p + (1 / 2 : ℝ) * F.pWeight p ≤ K.pWeight p
  linarith

lemma accept_potential_gain {H : DesignHypergraph V} {p : ℝ} {r : ℕ}
    (hr : 0 < r) (hp : 0 ≤ p) (hanti : H.IsAntichain)
    (hlow : LowLinks H p r) (c : Choice H p r) :
    potential H p r + 1 / (8 * (r : ℝ)) ≤
      potential (H.update ((H.layer c.layerIndex).link c.seed)) p r := by
  have hpos : 0 < c.seed.card := Finset.card_pos.mpr c.seed_nonempty
  have hlt := seed_card_lt_layer c.extension c.seed_not_edge
  have hgain := update_potential_gain
    (F := (H.layer c.layerIndex).link c.seed) hr hp hlow
    (link_layer_hasNonemptyEdges c.seed_not_edge)
    (fun _ hE => hanti.link_layer_outside_upClosure c.seed_nonempty hE)
    (fun E hE => by
      have hc := link_layer_isUniform H c.layerIndex c.seed E hE
      have hle := c.layer_le_rank
      omega)
  have hhalf : (1 / 2 : ℝ) * threshold r = 1 / (8 * (r : ℝ)) := by
    rw [threshold]
    ring
  have hh := mul_le_mul_of_nonneg_left c.heavy (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [hhalf] at hh
  dsimp [linkWeight] at hh
  linarith

lemma reject_potential_mono {H : DesignHypergraph V} {p : ℝ} {r : ℕ}
    (hr : 0 < r) (hp : 0 ≤ p) (hanti : H.IsAntichain)
    (hlow : LowLinks H p r) (c : Choice H p r) :
    potential H p r ≤ potential (H.update {c.seed}) p r := by
  have hgain := update_potential_gain (F := {c.seed}) hr hp hlow
    (by
      intro E hE
      have he := Finset.mem_singleton.mp hE
      subst E
      exact c.seed_nonempty)
    (by
      intro E hE
      have he := Finset.mem_singleton.mp hE
      subst E
      exact hanti.seed_outside_upClosure c.seed_not_edge c.extension)
    (by
      intro E hE
      have he := Finset.mem_singleton.mp hE
      subst E
      exact (seed_card_lt_layer c.extension c.seed_not_edge).trans_le c.layer_le_rank)
  have hw := ({c.seed} : DesignHypergraph V).pWeight_nonneg hp
  linarith

omit [Fintype V] [DecidableEq V] in
lemma potential_nonneg (H : DesignHypergraph V) {p : ℝ} (hp : 0 ≤ p) (r : ℕ) :
    0 ≤ potential H p r :=
  (ContainerWeight.belowRank H r).pWeight_nonneg hp

lemma terminal_potential_le {H : DesignHypergraph V} {p : ℝ} (hp : 0 ≤ p)
    (hne : H.HasNonemptyEdges) (hstop : Stop p H) (r : ℕ) :
    potential H p r ≤ p * Fintype.card V := by
  apply le_trans (pWeight_mono (show ContainerWeight.belowRank H r ⊆ H from
    fun E hE => (ContainerWeight.mem_belowRank.mp hE).1) hp)
  exact ContainerWeight.terminal_pWeight_le H hp (fun _ hE => hne hE) hstop

end JSP539.ContainerCore
end

section
-- JSP539.ContainerAlgorithm
/-
Copyright 2026 JSP539 formalization contributors.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy at http://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software distributed
under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
CONDITIONS OF ANY KIND, either express or implied.
-/

/-
# A finite, deterministic Campos--Samotij machine

Independent source implementing the algorithm of Section 3 of
Campos--Samotij, https://arxiv.org/abs/2408.06617 .
Termination uses strict growth of the generated upset. The state stores the
proved charging invariant, rather than a history of accepting steps.
Pinned compilation and verification records are in VERIFICATION.md.
-/

namespace JSP539.ContainerCore

open Erdos565 Erdos565.DesignHypergraph Erdos565.ContainerSelector

variable {V : Type*} [Fintype V] [DecidableEq V]

structure Parameters where
  rank : ℕ
  density : ℝ
  rank_pos : 0 < rank
  density_pos : 0 < density
  density_small : density ≤ 1 / (8 * (rank : ℝ) ^ 2)

/-- Every field following the two finite sets is an invariant with a proof. -/
structure State (q : Parameters) (V : Type*) [Fintype V] [DecidableEq V] where
  family : DesignHypergraph V
  fingerprint : Finset V
  antichain : family.IsAntichain
  bounded : family.IsBounded q.rank
  nonempty_edges : family.HasNonemptyEdges
  low_links : LowLinks family q.density q.rank
  budget : (fingerprint.card : ℝ) ≤
    8 * (q.rank : ℝ) ^ 2 * potential family q.density q.rank

noncomputable def initial (q : Parameters) (H : DesignHypergraph V)
    (hH : H.IsUniform q.rank) : State q V where
  family := H
  fingerprint := ∅
  antichain := hH.isAntichain
  bounded := hH.isBounded
  nonempty_edges := by
    intro E hE
    apply Finset.card_pos.mp
    rw [hH E hE]
    exact q.rank_pos
  low_links := by
    intro a ha L hL hLa
    rw [linkWeight_layer_eq_zero_of_uniform_of_ne hH (Nat.ne_of_lt ha)]
    positivity
  budget := by
    simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by positivity)
      (potential_nonneg H q.density_pos.le q.rank)

noncomputable def accept {q : Parameters} (s : State q V)
    (c : Choice s.family q.density q.rank) : State q V where
  family := s.family.update ((s.family.layer c.layerIndex).link c.seed)
  fingerprint := s.fingerprint ∪ c.seed
  antichain := s.antichain.update (acceptReplacement_isUniform c).isAntichain
    (s.antichain.link_layer_outside_upClosure c.seed_nonempty)
  bounded := s.bounded.update (by
    intro E hE
    have hc := acceptReplacement_isUniform c E hE
    have hle := c.layer_le_rank
    omega)
  nonempty_edges := s.nonempty_edges.update
    (link_layer_hasNonemptyEdges c.seed_not_edge)
  low_links := lowLinks_update_accept q.rank_pos q.density_pos.le s.antichain s.low_links c
  budget := by
    have hcard := Finset.card_union_le s.fingerprint c.seed
    have hcardR : ((s.fingerprint ∪ c.seed).card : ℝ) ≤
        s.fingerprint.card + c.seed.card := by exact_mod_cast hcard
    have hseed : (c.seed.card : ℝ) ≤ q.rank := by
      exact_mod_cast (seed_card_lt_layer c.extension c.seed_not_edge).le.trans c.layer_le_rank
    have hgain := accept_potential_gain q.rank_pos q.density_pos.le s.antichain s.low_links c
    have hbudget := s.budget
    have hfactor : (0 : ℝ) ≤ 8 * (q.rank : ℝ) ^ 2 := by positivity
    have hscaled := mul_le_mul_of_nonneg_left hgain hfactor
    have hr0 : (q.rank : ℝ) ≠ 0 := by exact_mod_cast q.rank_pos.ne'
    have hcharge : 8 * (q.rank : ℝ) ^ 2 * (1 / (8 * (q.rank : ℝ))) = q.rank := by
      field_simp [hr0]
    rw [mul_add, hcharge] at hscaled
    linarith

noncomputable def reject {q : Parameters} (s : State q V)
    (c : Choice s.family q.density q.rank) : State q V where
  family := s.family.update {c.seed}
  fingerprint := s.fingerprint
  antichain := s.antichain.update (singleton_isUniform c.seed).isAntichain (by
    intro E hE
    have he := Finset.mem_singleton.mp hE
    subst E
    exact s.antichain.seed_outside_upClosure c.seed_not_edge c.extension)
  bounded := s.bounded.update (by
    intro E hE
    have he := Finset.mem_singleton.mp hE
    subst E
    exact (seed_card_lt_layer c.extension c.seed_not_edge).le.trans c.layer_le_rank)
  nonempty_edges := s.nonempty_edges.update (by
    intro E hE
    have he := Finset.mem_singleton.mp hE
    subst E
    exact c.seed_nonempty)
  low_links := lowLinks_update_reject q.rank_pos q.density_pos.le
    (parameter_bounds q.rank_pos q.density_small).1
    (parameter_bounds q.rank_pos q.density_small).2 s.antichain s.low_links c
  budget := s.budget.trans (mul_le_mul_of_nonneg_left
    (reject_potential_mono q.rank_pos q.density_pos.le s.antichain s.low_links c)
    (by positivity))

/-- The selector depends on the current family, and never on the input set. -/
noncomputable def choice {q : Parameters} (s : State q V)
    (h : ¬ Stop q.density s.family) : Choice s.family q.density q.rank :=
  Classical.choice (exists_choice_of_not_stop q.rank_pos q.density_pos
    s.antichain s.bounded h)

noncomputable def next {q : Parameters} (I : Finset V) (s : State q V) : State q V := by
  classical
  exact if h : Stop q.density s.family then s
    else if (choice s h).seed ⊆ I then accept s (choice s h) else reject s (choice s h)

lemma next_of_stop {q : Parameters} (I : Finset V) (s : State q V)
    (h : Stop q.density s.family) : next I s = s := by
  classical
  simp [next, h]

lemma next_of_accept {q : Parameters} (I : Finset V) (s : State q V)
    (h : ¬ Stop q.density s.family) (hI : (choice s h).seed ⊆ I) :
    next I s = accept s (choice s h) := by
  classical
  simp [next, h, hI]

lemma next_of_reject {q : Parameters} (I : Finset V) (s : State q V)
    (h : ¬ Stop q.density s.family) (hI : ¬ (choice s h).seed ⊆ I) :
    next I s = reject s (choice s h) := by
  classical
  simp [next, h, hI]

lemma accept_rank_increases {q : Parameters} (s : State q V)
    (c : Choice s.family q.density q.rank) :
    s.family.upClosure.card < (accept s c).family.upClosure.card := by
  apply upRank_lt_update
  have hnon : ((s.family.layer c.layerIndex).link c.seed).Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    have hheavy := c.heavy
    have hpositive : 0 < threshold q.rank := by
      have hr : (0 : ℝ) < q.rank := by exact_mod_cast q.rank_pos
      rw [threshold]
      positivity
    simp only [linkWeight, he, pWeight_empty] at hheavy
    linarith
  obtain ⟨E, hE⟩ := hnon
  exact ⟨E, hE, s.antichain.link_layer_outside_upClosure c.seed_nonempty hE⟩

lemma reject_rank_increases {q : Parameters} (s : State q V)
    (c : Choice s.family q.density q.rank) :
    s.family.upClosure.card < (reject s c).family.upClosure.card := by
  apply upRank_lt_update
  exact ⟨c.seed, by simp,
    s.antichain.seed_outside_upClosure c.seed_not_edge c.extension⟩

lemma next_rank_increases {q : Parameters} (I : Finset V) (s : State q V)
    (h : ¬ Stop q.density s.family) :
    s.family.upClosure.card < (next I s).family.upClosure.card := by
  classical
  by_cases hI : (choice s h).seed ⊆ I
  · rw [next_of_accept I s h hI]
    exact accept_rank_increases s (choice s h)
  · rw [next_of_reject I s h hI]
    exact reject_rank_increases s (choice s h)

lemma next_upClosure_mono {q : Parameters} (I : Finset V) (s : State q V) :
    s.family.upClosure ⊆ (next I s).family.upClosure := by
  classical
  by_cases h : Stop q.density s.family
  · simpa only [next_of_stop I s h] using
      (Finset.Subset.rfl : s.family.upClosure ⊆ s.family.upClosure)
  · by_cases hI : (choice s h).seed ⊆ I
    · rw [next_of_accept I s h hI]
      exact upClosure_subset_update _ _
    · rw [next_of_reject I s h hI]
      exact upClosure_subset_update _ _

lemma next_fingerprint_mono {q : Parameters} (I : Finset V) (s : State q V) :
    s.fingerprint ⊆ (next I s).fingerprint := by
  classical
  by_cases h : Stop q.density s.family
  · simpa only [next_of_stop I s h] using
      (Finset.Subset.rfl : s.fingerprint ⊆ s.fingerprint)
  · by_cases hI : (choice s h).seed ⊆ I
    · rw [next_of_accept I s h hI]
      exact Finset.subset_union_left
    · simpa only [next_of_reject I s h hI, reject] using
        (Finset.Subset.rfl : s.fingerprint ⊆ s.fingerprint)

lemma next_fingerprint_subset {q : Parameters} (I : Finset V) (s : State q V)
    (hS : s.fingerprint ⊆ I) : (next I s).fingerprint ⊆ I := by
  classical
  by_cases h : Stop q.density s.family
  · simpa [next_of_stop I s h] using hS
  · by_cases hI : (choice s h).seed ⊆ I
    · rw [next_of_accept I s h hI]
      exact Finset.union_subset hS hI
    · rw [next_of_reject I s h hI]
      exact hS

lemma next_independent {q : Parameters} (I : Finset V) (s : State q V)
    (hI : s.family.IsIndependent I) : (next I s).family.IsIndependent I := by
  classical
  by_cases h : Stop q.density s.family
  · simpa [next_of_stop I s h] using hI
  · by_cases hseed : (choice s h).seed ⊆ I
    · rw [next_of_accept I s h hseed]
      exact hI.update ((hI.anti_hypergraph (layer_subset _ _)).link_of_subset hseed)
    · rw [next_of_reject I s h hseed]
      exact hI.update (isIndependent_singleton hseed)

/-- Bounded-fuel recursion is definitional, with an absorbing terminal state. -/
noncomputable def run {q : Parameters} (I : Finset V) : ℕ → State q V → State q V := by
  classical
  exact ContainerFuel.run (fun s => Stop q.density s.family) (next I)

lemma run_zero {q : Parameters} (I : Finset V) (s : State q V) : run I 0 s = s := rfl

lemma run_succ_stop {q : Parameters} (I : Finset V) (n : ℕ) (s : State q V)
    (h : Stop q.density s.family) : run I (n + 1) s = s := by
  classical
  exact ContainerFuel.run_succ_of_terminal _ _ h

lemma run_succ_active {q : Parameters} (I : Finset V) (n : ℕ) (s : State q V)
    (h : ¬ Stop q.density s.family) : run I (n + 1) s = run I n (next I s) := by
  classical
  exact ContainerFuel.run_succ_of_not_terminal _ _ h

/-- The entire algorithm terminates on every input, including non-independent ones. -/
lemma run_terminal {q : Parameters} (I : Finset V) (s : State q V) :
    Stop q.density (run I (2 ^ Fintype.card V + 1) s).family := by
  classical
  exact ContainerFuel.terminal_run_upClosure
    (fun s : State q V => Stop q.density s.family) (next I) State.family
    (next_rank_increases I) s

lemma run_upClosure_mono {q : Parameters} (I : Finset V) (n : ℕ) (s : State q V) :
    s.family.upClosure ⊆ (run I n s).family.upClosure := by
  classical
  induction n generalizing s with
  | zero => exact Finset.Subset.rfl
  | succ n ih =>
    by_cases h : Stop q.density s.family
    · simpa only [run_succ_stop I n s h] using
        (Finset.Subset.rfl : s.family.upClosure ⊆ s.family.upClosure)
    · rw [run_succ_active I n s h]
      exact (next_upClosure_mono I s).trans (ih (next I s))

lemma run_fingerprint_mono {q : Parameters} (I : Finset V) (n : ℕ) (s : State q V) :
    s.fingerprint ⊆ (run I n s).fingerprint := by
  classical
  induction n generalizing s with
  | zero => exact Finset.Subset.rfl
  | succ n ih =>
    by_cases h : Stop q.density s.family
    · simpa only [run_succ_stop I n s h] using
        (Finset.Subset.rfl : s.fingerprint ⊆ s.fingerprint)
    · rw [run_succ_active I n s h]
      exact (next_fingerprint_mono I s).trans (ih (next I s))

lemma run_fingerprint_subset {q : Parameters} (I : Finset V) (n : ℕ) (s : State q V)
    (hS : s.fingerprint ⊆ I) : (run I n s).fingerprint ⊆ I := by
  classical
  induction n generalizing s with
  | zero => exact hS
  | succ n ih =>
    by_cases h : Stop q.density s.family
    · simpa [run_succ_stop I n s h] using hS
    · rw [run_succ_active I n s h]
      exact ih (next I s) (next_fingerprint_subset I s hS)

lemma run_independent {q : Parameters} (I : Finset V) (n : ℕ) (s : State q V)
    (hI : s.family.IsIndependent I) : (run I n s).family.IsIndependent I := by
  classical
  induction n generalizing s with
  | zero => exact hI
  | succ n ih =>
    by_cases h : Stop q.density s.family
    · simpa [run_succ_stop I n s h] using hI
    · rw [run_succ_active I n s h]
      exact ih (next I s) (next_independent I s hI)

end JSP539.ContainerCore
end

section
-- JSP539.ContainerCore
/-
Copyright 2026 JSP539 formalization contributors.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy at http://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software distributed
under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
CONDITIONS OF ANY KIND, either express or implied.
-/

/-
# Finite hypergraph containers with deterministic reconstruction

This file packages the finite algorithm proved in `ContainerAlgorithm` into
Theorem A of Campos--Samotij, “Towards an optimal hypergraph container lemma”,
https://arxiv.org/abs/2408.06617 , Section 3. The reconstruction proof below is
independently written: every positive query lies in the final fingerprint, so
replaying that fingerprint gives exactly the original state at each round.

The public theorem `theoremA` assumes only finite uniformity, positive rank,
and the stated numerical density range. In particular, neither existence of
containers nor consistency of their reconstruction is an input hypothesis.
Pinned compilation and verification records are in VERIFICATION.md.
-/

namespace JSP539.ContainerCore

open Erdos565 Erdos565.DesignHypergraph Erdos565.ContainerSelector

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Replaying any intermediate set between the final fingerprint and the
original input produces the same state. This statement also applies to inputs
which are not independent. -/
lemma run_replay {q : Parameters} (I J : Finset V) (n : ℕ) (s : State q V)
    (hJI : J ⊆ I) (hout : (run I n s).fingerprint ⊆ J) :
    run J n s = run I n s := by
  classical
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    by_cases hstop : Stop q.density s.family
    · rw [run_succ_stop J n s hstop, run_succ_stop I n s hstop]
    · rw [run_succ_active I n s hstop] at hout
      have hnext : next J s = next I s := by
        by_cases hseed : (choice s hstop).seed ⊆ I
        · have hseed_next : (choice s hstop).seed ⊆ (next I s).fingerprint := by
            rw [next_of_accept I s hstop hseed]
            exact Finset.subset_union_right
          have hseedJ : (choice s hstop).seed ⊆ J :=
            (hseed_next.trans (run_fingerprint_mono I n (next I s))).trans hout
          rw [next_of_accept J s hstop hseedJ, next_of_accept I s hstop hseed]
        · have hseedJ : ¬ (choice s hstop).seed ⊆ J :=
            fun h => hseed (h.trans hJI)
          rw [next_of_reject J s hstop hseedJ, next_of_reject I s hstop hseed]
      rw [run_succ_active J n s hstop, run_succ_active I n s hstop, hnext]
      exact ih (next I s) hout

/-- A fixed fuel exceeding the number of possible members of an upset. -/
def fuel (V : Type*) [Fintype V] : ℕ := 2 ^ Fintype.card V + 1

noncomputable def output (q : Parameters) (H : DesignHypergraph V)
    (hH : H.IsUniform q.rank) (I : Finset V) : State q V :=
  run I (fuel V) (initial q H hH)

lemma output_terminal (q : Parameters) (H : DesignHypergraph V)
    (hH : H.IsUniform q.rank) (I : Finset V) :
    Stop q.density (output q H hH I).family :=
  run_terminal I (initial q H hH)

lemma output_fingerprint_subset (q : Parameters) (H : DesignHypergraph V)
    (hH : H.IsUniform q.rank) (I : Finset V) :
    (output q H hH I).fingerprint ⊆ I :=
  run_fingerprint_subset I (fuel V) (initial q H hH) (Finset.empty_subset I)

lemma output_independent (q : Parameters) (H : DesignHypergraph V)
    (hH : H.IsUniform q.rank) (I : Finset V) (hI : H.IsIndependent I) :
    (output q H hH I).family.IsIndependent I :=
  run_independent I (fuel V) (initial q H hH) hI

lemma output_upClosure (q : Parameters) (H : DesignHypergraph V)
    (hH : H.IsUniform q.rank) (I : Finset V) :
    H.upClosure ⊆ (output q H hH I).family.upClosure :=
  run_upClosure_mono I (fuel V) (initial q H hH)

/-- The full output, including its final hypergraph, is reconstructed from its
fingerprint alone. -/
lemma output_reconstruct (q : Parameters) (H : DesignHypergraph V)
    (hH : H.IsUniform q.rank) (I : Finset V) :
    output q H hH (output q H hH I).fingerprint = output q H hH I := by
  apply run_replay
  · exact output_fingerprint_subset q H hH I
  · exact Finset.Subset.rfl

lemma output_fingerprint_bound (q : Parameters) (H : DesignHypergraph V)
    (hH : H.IsUniform q.rank) (I : Finset V) :
    ((output q H hH I).fingerprint.card : ℝ) ≤
      8 * (q.rank : ℝ) ^ 2 * q.density * Fintype.card V := by
  have hb := (output q H hH I).budget
  have ht := terminal_potential_le q.density_pos.le
    (output q H hH I).nonempty_edges (output_terminal q H hH I) q.rank
  have hm := mul_le_mul_of_nonneg_left ht
    (by positivity : (0 : ℝ) ≤ 8 * (q.rank : ℝ) ^ 2)
  calc
    ((output q H hH I).fingerprint.card : ℝ) ≤
        8 * (q.rank : ℝ) ^ 2 * potential (output q H hH I).family q.density q.rank := hb
    _ ≤ 8 * (q.rank : ℝ) ^ 2 * (q.density * Fintype.card V) := hm
    _ = 8 * (q.rank : ℝ) ^ 2 * q.density * Fintype.card V := by ring

/-- A container is reconstructed by feeding the fingerprint into the same
canonical algorithm. This total definition also accepts unattained seeds. -/
noncomputable def containerMap (q : Parameters) (H : DesignHypergraph V)
    (hH : H.IsUniform q.rank) (S : Finset V) : Finset V :=
  (output q H hH S).family.containerVertices

noncomputable def fingerprints (q : Parameters) (H : DesignHypergraph V)
    (hH : H.IsUniform q.rank) : Finset (Finset V) := by
  classical
  exact (Finset.univ.filter H.IsIndependent).image
    (fun I => (output q H hH I).fingerprint)

lemma mem_fingerprints {q : Parameters} {H : DesignHypergraph V}
    {hH : H.IsUniform q.rank} {S : Finset V} :
    S ∈ fingerprints q H hH ↔
      ∃ I : Finset V, H.IsIndependent I ∧ (output q H hH I).fingerprint = S := by
  classical
  simp [fingerprints]

/-- The finite Campos--Samotij container theorem, with its actual fingerprint
family and total deterministic reconstruction map. No container theorem is
assumed anywhere in its proof. -/
theorem theoremA (H : DesignHypergraph V) (r : ℕ) (p : ℝ)
    (hr : 0 < r) (hH : H.IsUniform r) (hp : 0 < p)
    (hsmall : p ≤ 1 / (8 * (r : ℝ) ^ 2)) :
    ∃ (S : Finset (Finset V)) (C : Finset V → Finset V),
      (∀ I : Finset V, H.IsIndependent I →
        ∃ s ∈ S, s ⊆ I ∧ I ⊆ C s) ∧
      (∀ s ∈ S, (s.card : ℝ) ≤ 8 * (r : ℝ) ^ 2 * p * Fintype.card V) ∧
      (∀ s ∈ S, ∃ F : DesignHypergraph V,
        (∀ E ∈ F, E ⊆ C s ∧ 2 ≤ E.card) ∧
        F.Covers (H.restrict (C s)) ∧ F.pWeight p ≤ p * (C s).card) := by
  classical
  let q : Parameters := ⟨r, p, hr, hp, hsmall⟩
  let C := containerMap q H hH
  refine ⟨fingerprints q H hH, C, ?_, ?_, ?_⟩
  · intro I hI
    let s := (output q H hH I).fingerprint
    refine ⟨s, mem_fingerprints.mpr ⟨I, hI, rfl⟩,
      output_fingerprint_subset q H hH I, ?_⟩
    have hIC := (output_independent q H hH I hI).subset_containerVertices
    change I ⊆ (output q H hH s).family.containerVertices
    rw [show output q H hH s = output q H hH I from output_reconstruct q H hH I]
    exact hIC
  · intro s hs
    obtain ⟨I, hI, rfl⟩ := mem_fingerprints.mp hs
    exact output_fingerprint_bound q H hH I
  · intro s hs
    let T := output q H hH s
    refine ⟨T.family.aboveOne, ?_, ?_, ?_⟩
    · intro E hE
      exact ⟨T.antichain.aboveOne_subset_containerVertices hE,
        (mem_aboveOne.mp hE).2⟩
    · exact cover_restrict_by_aboveOne (output_upClosure q H hH s) T.nonempty_edges
    · exact output_terminal q H hH s

end JSP539.ContainerCore
end

section
-- JSP539.ContainerCounting
/-
Copyright 2026 JSP539 formalization contributors.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy at http://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software distributed
under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
CONDITIONS OF ANY KIND, either express or implied.
-/

/-
# Counting fingerprints by finite insertion

This elementary counting adaptation accompanies the fingerprint formulation of
Campos--Samotij Theorem A (https://arxiv.org/abs/2408.06617). It uses an explicit
finite insertion recursion, so neither an asymptotic entropy estimate nor an
assumed bound on the number of containers is required. Status: pinned execution records are in VERIFICATION.md.
-/

open scoped BigOperators

namespace JSP539.ContainerCore

open Erdos565 Erdos565.DesignHypergraph

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma card_biUnion_le_sum {A B : Type*} [DecidableEq B]
    (T : Finset A) (F : A → Finset B) :
    (T.biUnion F).card ≤ ∑ a ∈ T, (F a).card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (Finset.card_union_le (F a) (T.biUnion F)).trans
      (Nat.add_le_add_left ih _)

/-- All sets obtainable by at most `m` successive vertex insertions. -/
def fingerprintBall : ℕ → Finset (Finset V)
  | 0 => {∅}
  | m + 1 => insert ∅ ((Finset.univ : Finset V).biUnion
      (fun v => (fingerprintBall m).image (insert v)))

lemma mem_fingerprintBall_of_card_le {s : Finset V} {m : ℕ} (h : s.card ≤ m) :
    s ∈ fingerprintBall (V := V) m := by
  induction m generalizing s with
  | zero =>
    have hs : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    subst s
    simp [fingerprintBall]
  | succ m ih =>
    by_cases hs : s = ∅
    · simp [hs, fingerprintBall]
    · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      have hErase : (s.erase v).card ≤ m := by
        rw [Finset.card_erase_of_mem hv]
        omega
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨v, Finset.mem_univ v, Finset.mem_image.mpr
          ⟨s.erase v, ih hErase, Finset.insert_erase hv⟩⟩))

lemma card_fingerprintBall_le (m : ℕ) :
    (fingerprintBall (V := V) m).card ≤ (Fintype.card V + 1) ^ (m + 1) := by
  induction m with
  | zero => simp [fingerprintBall]
  | succ m ih =>
    let A := fingerprintBall (V := V) m
    have hUnion : ((Finset.univ : Finset V).biUnion
        (fun v => A.image (insert v))).card ≤ Fintype.card V * A.card := by
      apply le_trans (card_biUnion_le_sum _ _)
      calc
        ∑ v : V, (A.image (insert v)).card ≤ ∑ _v : V, A.card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
        _ = Fintype.card V * A.card := by simp
    have hOne : 1 ≤ (Fintype.card V + 1) ^ (m + 1) := by
      have hpos : 0 < (Fintype.card V + 1) ^ (m + 1) := by positivity
      omega
    calc
      (fingerprintBall (V := V) (m + 1)).card ≤
          1 + ((Finset.univ : Finset V).biUnion
            (fun v => A.image (insert v))).card := by
        simpa only [fingerprintBall, A, Nat.add_comm] using
          (Finset.card_insert_le (∅ : Finset V)
            ((Finset.univ : Finset V).biUnion (fun v => A.image (insert v))))
      _ ≤ 1 + Fintype.card V * A.card := Nat.add_le_add_left hUnion 1
      _ ≤ 1 + Fintype.card V * (Fintype.card V + 1) ^ (m + 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) 1
      _ ≤ (Fintype.card V + 1) ^ (m + 1) +
          Fintype.card V * (Fintype.card V + 1) ^ (m + 1) :=
        Nat.add_le_add_right hOne _
      _ = (Fintype.card V + 1) ^ ((m + 1) + 1) := by
        rw [pow_succ]
        ring

lemma family_card_le_of_fingerprint_bound (S : Finset (Finset V)) (B : ℝ)
    (hS : ∀ s ∈ S, (s.card : ℝ) ≤ B) :
    S.card ≤ (Fintype.card V + 1) ^ (⌊B⌋₊ + 1) := by
  have hsub : S ⊆ fingerprintBall (V := V) ⌊B⌋₊ := by
    intro s hs
    exact mem_fingerprintBall_of_card_le (Nat.le_floor (hS s hs))
  exact (Finset.card_le_card hsub).trans (card_fingerprintBall_le _)

lemma image_family_card_le_of_fingerprint_bound
    (S : Finset (Finset V)) (C : Finset V → Finset V) (B : ℝ)
    (hS : ∀ s ∈ S, (s.card : ℝ) ≤ B) :
    (S.image C).card ≤ (Fintype.card V + 1) ^ (⌊B⌋₊ + 1) :=
  Finset.card_image_le.trans (family_card_le_of_fingerprint_bound S B hS)

end JSP539.ContainerCore
end

section
-- JSP539.ContainerShrink
/-
Copyright 2026 JSP539 formalization contributors.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy at http://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software distributed
under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR
CONDITIONS OF ANY KIND, either express or implied.
-/

/-
# The quantitative shrinking form used for JSP539

Independent finite counting argument adapting Campos--Samotij Theorem A,
https://arxiv.org/abs/2408.06617 , Section 5, to the constants in the JSP539
probability budget. Edges in an oversized cover contribute degree zero. All
counts are over actual finite fibers of the original hypergraph.
Status: pinned execution records are in VERIFICATION.md.
-/

open scoped BigOperators

namespace JSP539.ContainerCore

open Erdos565 Erdos565.DesignHypergraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma degree_eq_zero_of_uniform_card_lt {H : DesignHypergraph V} {r : ℕ}
    (hH : H.IsUniform r) {E : Finset V} (hE : r < E.card) : H.degree E = 0 := by
  rw [degree, Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro A hA
  obtain ⟨hAH, hEA⟩ := Finset.mem_filter.mp hA
  have hc := Finset.card_le_card hEA
  rw [hH A hAH] at hc
  omega

omit [Fintype V] in
/-- Count covered edges by the union of their degree fibers. -/
lemma card_restrict_le_sum_degrees {H F : DesignHypergraph V} {C : Finset V}
    (hcover : F.Covers (H.restrict C)) :
    (H.restrict C).card ≤ ∑ E ∈ F, H.degree E := by
  have hsub : H.restrict C ⊆ F.biUnion (fun E => H.filter (fun A => E ⊆ A)) := by
    intro A hA
    obtain ⟨E, hEF, hEA⟩ := hcover A hA
    exact Finset.mem_biUnion.mpr
      ⟨E, hEF, Finset.mem_filter.mpr ⟨(mem_restrict.mp hA).1, hEA⟩⟩
  exact (Finset.card_le_card hsub).trans (card_biUnion_le_sum _ _)

end JSP539.ContainerCore
end

/- Containers of small integer Roth rank -/

/- Finite containers for the sparse covering obstruction from @cristian-frunze, note 229503. -/

/- SeedGraphs -/

open Finset Erdos565 Erdos565.DesignHypergraph
namespace Erdos142SparseSeed
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The unordered nondegenerate triples with arithmetic midpoint in the field. -/
def tripleGraph (F : Type*) [Field F] [Fintype F] [DecidableEq F] : DesignHypergraph F :=
  by classical exact univ.filter fun E : Finset F => E.card = 3 ∧ ∃ a b c : F, E={a,b,c} ∧ a+c=2*b

lemma triple_uniform : (tripleGraph F).IsUniform 3 := by
  intro E he
  exact (mem_filter.mp he).2.1

private def completions (u v : F) : Finset (Finset F) :=
  {{u,v,2*u-v}, {u,v,2*v-u}, {u,v,(u+v)/2}}

omit [Fintype F] in
private lemma in_completions {a b c u v : F} (h2 : (2:F)≠0) (h : a+c=2*b)
    (hu:u∈({a,b,c}:Finset F)) (hv:v∈({a,b,c}:Finset F)) (hne:u≠v) :
    ({a,b,c}:Finset F) ∈ completions u v := by
  have ea : 2*b-c=a := by linear_combination -h
  have ec : 2*b-a=c := by linear_combination -h
  have eb : (a+c)/2=b := (div_eq_iff h2).2 (by linear_combination h)
  have eb' : (c+a)/2=b := by rw [add_comm,eb]
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with h1|h1|h1 <;> rcases hv with h2'|h2'|h2' <;> subst u <;> subst v <;>
    first | exact (hne rfl).elim | simp [completions,ea,ec,eb,eb',Finset.insert_comm,Finset.pair_comm]

  all_goals first | left; ext w; simp; tauto | right; right; ext w; simp; tauto

lemma triple_codegree (h2 : (2:F)≠0) (E : Finset F) (he : 2≤E.card) :
    (tripleGraph F).degree E ≤ 3 := by
  obtain ⟨u,v,hu,hv,huv⟩ := one_lt_card_iff.mp he
  have sub : (tripleGraph F).filter (fun A => E ⊆ A) ⊆ completions u v := by
    intro A hA
    obtain ⟨ha,hsub⟩ := mem_filter.mp hA
    obtain ⟨a,b,c,rfl,habc⟩ := (mem_filter.mp ha).2.2
    exact in_completions h2 habc (hsub hu) (hsub hv) huv
  exact (card_le_card sub).trans (by
    unfold completions
    exact le_trans (card_insert_le _ _) (by
      have := card_insert_le ({u,v,2*v-u}:Finset F) {({u,v,(u+v)/2}:Finset F)}
      simpa using Nat.add_le_add_right this 1))
end Erdos142SparseSeed

/- SeedSuper -/

/- Exact two-point statistics for independent affine sampling over a finite field.
All slopes are sampled. A zero slope can subsequently be excluded as one bad choice. -/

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

open Finset Erdos565 Erdos565.DesignHypergraph Erdos142AffineSampling
namespace Erdos142SparseSeed
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private noncomputable def pick (E : Finset F) : F :=
  if h:E.Nonempty then h.choose else 0

omit [Fintype F] in
private lemma rank_deletion (H : DesignHypergraph F) (hH:H.IsUniform 3) (Y:Finset F) (R:ℕ)
    (hr : ∀ B ⊆ Y, H.IsIndependent B → B.card ≤ R) :
    Y.card ≤ R + (H.restrict Y).card := by
  classical
  let T := (H.restrict Y).image pick
  have hind : H.IsIndependent (Y \ T) := by
    intro e he hsub
    have hloc : e ⊆ Y := hsub.trans sdiff_subset
    have hp : pick e ∈ e := by
      have hn : e.Nonempty := card_pos.mp (by rw [hH e he]; decide)
      simp [pick,hn,hn.choose_spec]
    have hmem : pick e ∈ T := mem_image_of_mem _ (mem_restrict.mpr ⟨he,hloc⟩)
    exact (mem_sdiff.mp (hsub hp)).2 hmem
  have hsmall := hr (Y \ T) sdiff_subset hind
  have hit : (Y ∩ T).card ≤ (H.restrict Y).card :=
    (card_le_card inter_subset_right).trans card_image_le
  have := card_sdiff_add_card_inter Y T
  omega

private lemma image_independent {a b:F} (ha:a≠0) (B : Finset F)
    (hB:(tripleGraph F).IsIndependent B) :
    (tripleGraph F).IsIndependent (B.image fun x => a*x+b) := by
  classical
  intro e he heB
  obtain ⟨hcard,x,y,z,rfl,hmid⟩ := (mem_filter.mp he).2
  obtain ⟨x',hx,rfl⟩ := mem_image.mp (heB (by simp : x∈({x,y,z}:Finset F)))
  obtain ⟨y',hy,rfl⟩ := mem_image.mp (heB (by simp : y∈({a*x'+b,y,z}:Finset F)))
  obtain ⟨z',hz,rfl⟩ := mem_image.mp (heB (by simp : z∈({a*x'+b,a*y'+b,z}:Finset F)))
  have hmc : a*(x'+z'-2*y')=0 := by linear_combination hmid
  have h' := (mul_eq_zero.mp hmc).resolve_left ha
  have hh : ({x',y',z'}:Finset F).card=3 := by
    have hc := card_image_le (s:=({x',y',z'}:Finset F)) (f:=fun w => a*w+b)
    simp only [image_insert,image_singleton] at hc
    have hle : ({x',y',z'}:Finset F).card≤3 := by
      have h1 := card_insert_le x' {y',z'}
      have h2 := card_insert_le y' {z'}
      simp only [card_singleton] at h2
      omega
    omega
  apply hB {x',y',z'} (mem_filter.mpr ⟨mem_univ _,hh,x',y',z',rfl,sub_eq_zero.mp h'⟩)
  simpa [insert_subset_iff] using And.intro hx (And.intro hy hz)

/-- Affine supersaturation, with a single factor of the test-set size in the denominator. -/
theorem affine_supersaturation (W C : Finset F) (R : ℕ)
    (hw : ∀ I ⊆ W, (tripleGraph F).IsIndependent I → I.card≤R) :
    ((Fintype.card F:ℝ)-1)*W.card*C.card ≤
      (Fintype.card F:ℝ)^2*R + (((tripleGraph F).restrict C).card:ℝ)*W.card^2 := by
  classical
  let ret (u:F×F) := C.filter (fun x => u.1≠0 ∧ ev u x∈W)
  let H := tripleGraph F
  have hr (u:F×F) : (ret u).card ≤ R + (H.restrict (ret u)).card := by
    apply rank_deletion H triple_uniform
    intro B hB hi
    by_cases hu:u.1=0
    · have hnone : ret u=∅ := by simp [ret,hu]
      have : B=∅ := subset_empty.mp (hnone ▸ hB)
      simp [this]
    · have hinj : Function.Injective (fun x => ev u x) := by
        intro x y he
        exact mul_left_cancel₀ hu (add_right_cancel he)
      have hw' : B.image (ev u) ⊆ W := by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        exact (mem_filter.mp (hB hy)).2.2
      rw [←card_image_of_injective B hinj]
      apply hw _ hw'
      exact image_independent hu B hi
  have left : ∑ u:F×F, ((ret u).card:ℝ) = ((Fintype.card F:ℝ)-1)*W.card*C.card := by
    have eq (u:F×F) : ((ret u).card:ℝ)=∑ z∈C, active W u z := by
      by_cases hu:u.1=0
      · simp [ret,active,hu]
      · simp [ret,active,hu,indicator]
        calc _ = ∑ _z ∈ C.filter (fun z => ev u z∈W), (1:ℝ) := by simp
             _ = _ := by
               rw [Finset.sum_filter]
               apply Finset.sum_congr rfl
               intro z hz
               by_cases h : ev u z ∈ W <;> simp [h]
    simp_rw [eq]
    rw [sum_comm]
    simp [sum_active,mul_comm]
  have right : ∑ u:F×F, ((H.restrict (ret u)).card:ℝ) ≤
      ((H.restrict C).card:ℝ)*W.card^2 := by
    let E := H.restrict C
    have count (u:F×F) : ((H.restrict (ret u)).card:ℝ) =
        ∑ e∈E, if e⊆ret u then (1:ℝ) else 0 := by
      have eq : H.restrict (ret u) = E.filter (fun e => e⊆ret u) := by
        ext e
        simp only [E,mem_filter,mem_restrict]
        constructor
        · intro ⟨he,hs⟩
          exact ⟨⟨he,hs.trans (filter_subset _ _)⟩,hs⟩
        · rintro ⟨⟨he,-⟩,hs⟩
          exact ⟨he,hs⟩
      simp [eq]
    simp_rw [count]
    rw [sum_comm]
    apply le_trans (sum_le_sum (g:=fun _ => (W.card:ℝ)^2) ?_)
    · simp [E,mul_comm]
    intro e he
    have hc := triple_uniform e (mem_restrict.mp he).1
    obtain ⟨x,y,hx,hy,hxy⟩ := one_lt_card_iff.mp (by omega : 1<e.card)
    calc
      _ ≤ ∑ u:F×F, active W u x*active W u y := by
        apply sum_le_sum
        intro u _
        by_cases hsub:e⊆ret u
        · obtain ⟨hu,hx'⟩ := (mem_filter.mp (hsub hx)).2
          have hy' := (mem_filter.mp (hsub hy)).2.2
          simp [hsub,active,hu,indicator,hx',hy']
        · simp only [if_neg hsub]
          simp only [active,indicator]
          positivity
      _ ≤ _ := by rw [sum_active_two W hxy]; exact sub_le_self _ (Nat.cast_nonneg _)
  have tot : ∑ u:F×F, ((ret u).card:ℝ) ≤ ∑ u:F×F, ((R:ℝ) + (H.restrict (ret u)).card) := by
    apply sum_le_sum
    intro u _
    exact_mod_cast hr u
  rw [left,sum_add_distrib] at tot
  simp only [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul] at tot
  change _ ≤ _ + ((H.restrict C).card:ℝ)*W.card^2
  linarith [show (Fintype.card F:ℝ)^2*R = (Fintype.card F * (Fintype.card F:ℝ))*R by ring]
end Erdos142SparseSeed

/- SeedInterval -/

open Finset Erdos565 Erdos565.DesignHypergraph Erdos142
open Erdos142SparseRoth
namespace Erdos142SparseSeed

private lemma nat_inj {p M : ℕ} (hM:M<p) : Set.InjOn (fun t:ℕ => (t:ZMod p)) (Icc 1 M : Finset ℕ) := by
  intro x hx y hy hxy
  have h := (ZMod.natCast_eq_natCast_iff' x y p).mp hxy
  have hx' := (mem_Icc.mp hx).2
  have hy' := (mem_Icc.mp hy).2
  simpa [Nat.mod_eq_of_lt (by omega : x<p),Nat.mod_eq_of_lt (by omega : y<p)] using h

lemma short_natcast_injective {p N:ℕ} (h:N<p) {A:Finset ℕ} (ha:A⊆Icc 1 N) :
    Set.InjOn (fun t:ℕ => (t:ZMod p)) (A:Set ℕ) :=
  (nat_inj h).mono (by exact_mod_cast ha)

private lemma not_midpoint {A:Finset ℕ} (hA:(A:Set ℕ).IsAPOfLengthFree 3)
    {x y z:ℕ} (hx:x∈A) (hy:y∈A) (hz:z∈A) (h:x+z=2*y) : x=y := by
  by_contra hne
  apply (apFree_iff (by decide : 1<3)).mp hA
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨x,y-x,by omega,?_⟩
    intro i hi
    interval_cases i
    · simpa using hx
    · simpa [show x+(y-x)=y by omega] using hy
    · simpa [show x+2*(y-x)=z by omega] using hz
  · refine ⟨z,y-z,by omega,?_⟩
    intro i hi
    interval_cases i
    · simpa using hz
    · simpa [show z+(y-z)=y by omega] using hy
    · simpa [show z+2*(y-z)=x by omega] using hx

lemma cast_independent {p N:ℕ} [Fact p.Prime] (hN:2*N<p) {A:Finset ℕ}
    (ha:A ⊆ Icc 1 N) (hA:(A:Set ℕ).IsAPOfLengthFree 3) :
    (tripleGraph (ZMod p)).IsIndependent (A.image fun n:ℕ => (n:ZMod p)) := by
  classical
  intro e he hsub
  obtain ⟨hcard,a,b,c,rfl,hmid⟩ := (mem_filter.mp he).2
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (hsub (by simp : a∈({a,b,c}:Finset (ZMod p))))
  obtain ⟨y,hy,rfl⟩ := mem_image.mp (hsub (by simp : b∈({(x:ZMod p),b,c}:Finset (ZMod p))))
  obtain ⟨z,hz,rfl⟩ := mem_image.mp (hsub (by simp : c∈({(x:ZMod p),(y:ZMod p),c}:Finset (ZMod p))))
  have hx' := (mem_Icc.mp (ha hx)).2
  have hy' := (mem_Icc.mp (ha hy)).2
  have hz' := (mem_Icc.mp (ha hz)).2
  have hs : ((x+z:ℕ):ZMod p) = ((2*y:ℕ): ZMod p) := by simpa using hmid
  have hc := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hs
  rw [Nat.mod_eq_of_lt (by omega : x+z<p),Nat.mod_eq_of_lt (by omega : 2*y<p)] at hc
  have eq := not_midpoint hA hx hy hz hc
  subst y
  simp only [insert_idem] at hcard
  have := card_insert_le (x:ZMod p) {(z:ZMod p)}
  simp only [card_singleton] at this
  omega

noncomputable def digitWindow {p:ℕ} (M:ℕ) : Finset (ZMod p) := (Icc 1 M).image (fun t:ℕ => (t:ZMod p))

lemma digitWindow_card {p M:ℕ} (hM:M<p) : (digitWindow (p:=p) M).card=M := by
  rw [digitWindow,card_image_of_injOn (nat_inj hM),Nat.card_Icc]
  omega

lemma digitWindow_rank {p M:ℕ} [Fact p.Prime] (hM:M<p) (I:Finset (ZMod p))
    (hI:I⊆digitWindow M) (hind:(tripleGraph (ZMod p)).IsIndependent I) :
    I.card ≤ r 3 M := by
  classical
  let B := I.image ZMod.val
  have hB : B ⊆ Icc 1 M := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (hI hx)
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (lt_of_le_of_lt (mem_Icc.mp hz).2 hM)] using hz
  have hcard : B.card=I.card := card_image_of_injective _ (ZMod.val_injective p)
  rw [←hcard]
  apply card_le_r hB
  apply (apFree_iff (by decide : 1<3)).2
  rintro ⟨a,d,hd,all⟩
  have hx (i:ℕ) (hi:i<3) : ((a+i*d:ℕ):ZMod p)∈I := by
    obtain ⟨x,hx,he⟩ := mem_image.mp (all i hi)
    rw [←he,ZMod.natCast_zmod_val]
    exact hx
  have memB (i:ℕ) (hi:i<3) : a+i*d∈B := all i hi
  have inj := short_natcast_injective hM hB
  have eqs (i j:ℕ) (hi:i<3) (hj:j<3) (hne:i≠j) :
      ((a+i*d:ℕ):ZMod p)≠((a+j*d:ℕ):ZMod p) := by
    intro h
    have he := inj (memB i hi) (memB j hj) h
    exact hne (Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel he))
  let f := fun i:ℕ => ((a+i*d:ℕ):ZMod p)
  have eg : ({f 0,f 1,f 2}:Finset (ZMod p))∈tripleGraph (ZMod p) := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_,f 0,f 1,f 2,rfl,?_⟩
    · have h01 : f 0≠f 1 := eqs 0 1 (by decide) (by decide) (by decide)
      have h02 : f 0≠f 2 := eqs 0 2 (by decide) (by decide) (by decide)
      have h12 : f 1≠f 2 := eqs 1 2 (by decide) (by decide) (by decide)
      simp [h01,h02,h12]
    · simp [f]; ring
  apply hind _ eg
  simp only [insert_subset_iff,singleton_subset_iff]
  exact ⟨hx 0 (by decide),hx 1 (by decide),hx 2 (by decide)⟩
end Erdos142SparseSeed

/- SeedContainer -/

/- Based on the sparse-cover disproof of @cristian-frunze, note 229503.
The container module is the Apache-2.0 port credited at the top of its source. -/

open Finset Erdos565 Erdos565.DesignHypergraph JSP539.ContainerCore
open scoped BigOperators
namespace Erdos142SparseSeed

/-- One application of the finite container theorem for triple systems of pair codegree three. -/
theorem sparse_containers {V : Type*} [Fintype V] [DecidableEq V]
    (H : DesignHypergraph V) (hH : H.IsUniform 3)
    (hd : ∀ E : Finset V, 2 ≤ E.card → H.degree E ≤ 3)
    {τ : ℝ} (hp : 0 < τ) (hsmall : τ ≤ 1/72) :
    ∃ Cs : Finset (Finset V),
      (∀ I : Finset V, H.IsIndependent I → ∃ C ∈ Cs, I ⊆ C) ∧
      Cs.card ≤ (Fintype.card V + 1) ^ (⌊72*τ*Fintype.card V⌋₊+1) ∧
      ∀ C ∈ Cs, τ^2 * ((H.restrict C).card : ℝ) ≤ 3*C.card := by
  classical
  obtain ⟨S, f, cover, sizes, weights⟩ := theoremA H 3 τ (by decide) hH hp (by norm_num at *; exact hsmall)
  refine ⟨S.image f, ?_, ?_, ?_⟩
  · intro I hi
    obtain ⟨s, hs, -, hI⟩ := cover I hi
    exact ⟨f s, mem_image_of_mem f hs, hI⟩
  · apply image_family_card_le_of_fingerprint_bound
    intro s hs
    convert sizes s hs using 1
    norm_num
  · intro C hC
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hC
    obtain ⟨F, hF, hc, hw⟩ := weights s hs
    have hcard : ((H.restrict (f s)).card : ℝ) ≤ ∑ E ∈ F, (H.degree E : ℝ) := by
      exact_mod_cast card_restrict_le_sum_degrees hc
    have hτ : τ ≤ 1 := by linarith
    have term (E : Finset V) (he : E ∈ F) : τ^3 * H.degree E ≤ 3*τ^E.card := by
      by_cases ht : E.card ≤ 3
      · have hd' : (H.degree E : ℝ) ≤ 3 := by exact_mod_cast hd E (hF E he).2
        have ht' : τ^3 ≤ τ^E.card := pow_le_pow_of_le_one hp.le hτ ht
        calc τ^3 * H.degree E ≤ τ^3 * 3 := mul_le_mul_of_nonneg_left hd' (by positivity)
             _ ≤ 3 * τ^E.card := by linarith
      · rw [degree_eq_zero_of_uniform_card_lt hH (by omega : 3<E.card)]
        simp only [Nat.cast_zero,mul_zero]
        positivity
    have bound : τ^3 * ((H.restrict (f s)).card : ℝ) ≤ 3*(τ*(f s).card) := calc
      _ ≤ τ^3 * ∑ E ∈ F, (H.degree E : ℝ) := mul_le_mul_of_nonneg_left hcard (by positivity)
      _ = ∑ E ∈ F, τ^3 * H.degree E := by rw [mul_sum]
      _ ≤ ∑ E ∈ F, 3*τ^E.card := sum_le_sum term
      _ = 3*F.pWeight τ := by rw [pWeight,weight,mul_sum]
      _ ≤ _ := by linarith
    apply le_of_mul_le_mul_left (a := τ) _ hp
    nlinarith only [bound]

end Erdos142SparseSeed

/- SeedFamily -/

open Finset Erdos565 Erdos565.DesignHypergraph Erdos142
namespace Erdos142SparseSeed

/-- A finite, reconstructible container family for the ordinary interval.
The affine estimate is uniform in the comparison length M. -/
theorem interval_containers {N M:ℕ} (hn:0<N) (hm:0<M) (hmn:M≤N)
    {τ:ℝ} (ht:0<τ) (hsmall:τ≤1/72) :
    ∃ Cs:Finset (Finset ℕ),
      Cs.card≤(4*N+1)^(⌊288*τ*N⌋₊+1) ∧
      (∀ C∈Cs, C⊆Icc 1 N ∧ (C.card:ℝ)≤8*N*((r 3 M:ℝ)/M)+6*M/τ^2) ∧
      ∀ B:Finset ℕ, B⊆Icc 1 N → (B:Set ℕ).IsAPOfLengthFree 3 → ∃ C∈Cs,B⊆C := by
  classical
  obtain ⟨p,hp,lo,up⟩ := Nat.exists_prime_lt_and_le_two_mul (2*N) (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2:ZMod p)≠0 := by
    intro h
    have hm := (ZMod.natCast_eq_natCast_iff' 2 0 p).mp (by simpa using h)
    simp [Nat.mod_eq_of_lt (by omega : 2<p)] at hm
  have hpN : p≤4*N := by omega
  let H := tripleGraph (ZMod p)
  obtain ⟨FC,cover,cnt,cap⟩ := sparse_containers H triple_uniform (triple_codegree h2) ht hsmall
  let take (C : Finset (ZMod p)) : Finset ℕ := (Icc 1 N).filter (fun x : ℕ => (x:ZMod p)∈C)
  refine ⟨FC.image take,?_,?_,?_⟩
  · rw [ZMod.card] at cnt
    apply card_image_le.trans (cnt.trans ?_)
    have cc : 72*τ*(p:ℝ) ≤ 288*τ*(N:ℝ) := by
      have hpn : (p:ℝ)≤4*N := by exact_mod_cast hpN
      nlinarith [mul_le_mul_of_nonneg_left hpn ht.le]
    exact (Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by have := Nat.floor_mono cc; omega))
  · intro C hC
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hC
    refine ⟨filter_subset _ _,?_⟩
    have hpM : M<p := by omega
    have sub : (take D).card≤D.card := card_le_card_of_injOn (fun t:ℕ => (t:ZMod p))
      (fun _ hx => (mem_filter.mp hx).2) (short_natcast_injective (by omega : N<p) (filter_subset _ _))
    have supers := affine_supersaturation (digitWindow (p:=p) M) D (r 3 M) (digitWindow_rank hpM)
    rw [ZMod.card,digitWindow_card hpM] at supers
    have ec := cap D hD
    have bound : (D.card:ℝ)≤p := by exact_mod_cast (card_le_card (subset_univ D)).trans_eq (by simp : (univ:Finset (ZMod p)).card=p)
    have ex : (((H.restrict D).card):ℝ) ≤ 3*(p:ℝ)/τ^2 :=
      (le_div_iff₀ (by positivity)).mpr (by nlinarith [ec])
    have hpr : 2≤(p:ℝ) := by exact_mod_cast (by omega : 2≤p)
    have hmr : 0<(M:ℝ) := by exact_mod_cast hm
    have hleft : (p:ℝ)*M*D.card ≤ 2*((p-1:ℝ)*M*D.card) := by
      nlinarith [mul_nonneg (by linarith : (p:ℝ)-2≥0) (by positivity : 0≤(M:ℝ)*(D.card:ℝ))]
    have right : (p:ℝ)*M*D.card ≤ 2*((p:ℝ)^2*r 3 M + (3*(p:ℝ)/τ^2)*(M:ℝ)^2) := by
      have hmul := mul_le_mul_of_nonneg_right ex (sq_nonneg (M:ℝ))
      change ((p:ℝ)-1)*M*D.card ≤ _ + ((H.restrict D).card:ℝ)*_ at supers
      linarith
    have hd : (D.card:ℝ)≤2*p*((r 3 M:ℝ)/M)+6*M/τ^2 := by
      apply le_of_mul_le_mul_left (a:=(p:ℝ)*M) _ (by positivity)
      calc (p:ℝ)*M*D.card ≤ 2*((p:ℝ)^2*r 3 M + (3*(p:ℝ)/τ^2)*(M:ℝ)^2) := right
           _ = _ := by field_simp; ring
    have pn : (p:ℝ)≤4*N := by exact_mod_cast hpN
    exact (by exact_mod_cast sub : ((take D).card:ℝ)≤D.card).trans (hd.trans (by
      nlinarith [mul_le_mul_of_nonneg_right pn (by positivity : 0≤(r 3 M:ℝ)/M)]))
  · intro B hBN hfree
    obtain ⟨D,hD,sub⟩ := cover _ (cast_independent lo hBN hfree)
    exact ⟨take D,mem_image_of_mem _ hD,fun x hx => mem_filter.mpr ⟨hBN hx,sub (mem_image_of_mem _ hx)⟩⟩
end Erdos142SparseSeed

/- SeedAudit -/

theorem Erdos142DenseCover.disproof :
    ¬ OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1.H1 :=
  Erdos142CoverConsequence.disproof_of_seed
    (Erdos142SparseParams.seed_of_family Erdos142SparseSeed.interval_containers)

#print axioms Erdos142DenseCover.disproof

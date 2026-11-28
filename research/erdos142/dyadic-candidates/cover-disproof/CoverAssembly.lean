import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1
import Mathlib


/-! The scale recurrence proposed in @cristian-frunze's event note 229503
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

#print axioms Erdos142CoverConsequence.disproof_of_seed

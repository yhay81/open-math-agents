import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3
import Mathlib

/-!
# Interpolation for progression-free extremal sets

For fixed `k ≥ 3`, changing the interval length by a sublinear amount
changes its extremal cardinality by a relative error tending to zero.
`increment_behrend` gives a finite bound and `from_squares` transfers
an independently established asymptotic on squares to all integers.
The finite estimate applies to every base point; it gives every power
exponent below one, whereas one-point increments rule out exponent one for k=3.

The product inequality appears in Fox–Pohoata, arXiv:1908.09905v2, §2,
(2.2). The witness immediately after (2.2) fails for U = V = {1, 2}.
We check this endpoint and pack in base 2n−1 with high digit u−1.
For comparison, @eilamc14's event notes 153540 and 154903 give sublinear
stability and a product estimate at the longer spacing (2h+1)M+h.
The quantitative estimate and its k=3 endpoint obstruction are below.

Interval extremizers, monotonicity and subadditivity are imported from
@mucoucah's reduction in lefttosolve2/open-math-agents, PR 7180.
-/

namespace Erdos142Event

private theorem unique_high_digit {B u v s t n : ℕ} (hgap : 2 * n < B + 2)
    (hs : 2 ≤ s ∧ s ≤ 2 * n) (ht : 2 ≤ t ∧ t ≤ 2 * n)
    (h : B * u + s = B * v + t) : u = v := by
  rcases lt_trichotomy u v with huv | huv | hvu
  · have hmul := Nat.mul_le_mul_left B (show u + 1 ≤ v by omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  · exact huv
  · have hmul := Nat.mul_le_mul_left B (show v + 1 ≤ u by omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

/-- A positive-step progression in the packed set projects to a positive-step progression in at least one digit. -/
theorem progression_in_digits {k n B a d : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n)
    (hB : 2 * (n - 1) < B) (hd : 0 < d) (x y : ℕ → ℕ)
    (hy : ∀ i < k, 1 ≤ y i ∧ y i ≤ n)
    (hrep : ∀ i < k, B * x i + y i = a + i * d) :
    (∃ t : ℕ, 0 < t ∧ ∀ i < k, x i = x 0 + i * t) ∨
    (∃ t : ℕ, 0 < t ∧ ∀ i < k, y i = y 0 + i * t) := by
  have hgap : 2 * n < B + 2 := by omega
  have hstep (i : ℕ) (hi : i + 2 < k) :
      x (i + 2) + x i = 2 * x (i + 1) := by
    have h0 := hy i (by omega)
    have h1 := hy (i + 1) (by omega)
    have h2 := hy (i + 2) hi
    apply unique_high_digit hgap (s := y (i + 2) + y i) (t := 2 * y (i + 1))
    · omega
    · omega
    · nlinarith only [hrep i (by omega), hrep (i + 1) (by omega), hrep (i + 2) hi]
  have h0 := hrep 0 (by omega)
  have h1 := hrep 1 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at h0
  simp only [Nat.one_mul] at h1
  have hx01 : x 0 ≤ x 1 := by
    by_contra! hlt
    have hmul := Nat.mul_le_mul_left B (show x 1 + 1 ≤ x 0 by omega)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    have hy0 := hy 0 (by omega)
    have hy1 := hy 1 (by omega)
    omega
  let t := x 1 - x 0
  have hinc (i : ℕ) : i + 1 < k → x (i + 1) = x i + t := by
    induction i with
    | zero => intro; dsimp [t]; omega
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hnext := hstep i hi
      change x (i + 2) = x (i + 1) + t
      omega
  have hall (i : ℕ) : i < k → x i = x 0 + i * t := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [hinc i hi, ih (by omega), Nat.succ_mul, Nat.add_assoc]
  by_cases ht : 0 < t
  · exact Or.inl ⟨t, ht, hall⟩
  · right
    refine ⟨d, hd, fun i hi ↦ ?_⟩
    have hx : x i = x 0 := by
      simpa [show t = 0 by omega] using hall i hi
    have h := hrep i hi
    rw [hx] at h
    omega

/-- The displayed product witness following Fox–Pohoata (2.2), specialized to two two-point sets. -/
theorem printed_witness_counterexample :
    let U : Finset ℕ := {1, 2}
    let V : Finset ℕ := {1, 2}
    let W := (U.product V).image (fun uv ↦ 2 * uv.1 * (2 - 1) + uv.2)
    ThreeAPFree (U : Set ℕ) ∧ ThreeAPFree (V : Set ℕ) ∧
      W = {3, 4, 5, 6} ∧ ¬ ThreeAPFree (W : Set ℕ) := by
  decide

open Erdos142 Finset OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- Pack one extremal set into the digits of another, with a gap that prevents carries. -/
theorem product_bound {k m n : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    r k m * r k n ≤ r k ((2 * n - 1) * (m - 1) + n) := by
  classical
  have hk' : 1 < k := by omega
  obtain ⟨A, hA, hfA, hcardA⟩ := exists_maximizer hk' m
  obtain ⟨D, hD, hfD, hcardD⟩ := exists_maximizer hk' n
  let B := 2 * n - 1
  let pack (p : ℕ × ℕ) := B * (p.1 - 1) + p.2
  let S := (A ×ˢ D).image pack
  have bounds {p : ℕ × ℕ} (hp : p ∈ A ×ˢ D) :
      (1 ≤ p.1 ∧ p.1 ≤ m) ∧ 1 ≤ p.2 ∧ p.2 ≤ n :=
    ⟨mem_Icc.mp (hA (mem_product.mp hp).1), mem_Icc.mp (hD (mem_product.mp hp).2)⟩
  have before {p q : ℕ × ℕ} (hp : p ∈ A ×ˢ D) (hq : q ∈ A ×ˢ D)
      (hlt : p.1 < q.1) : pack p < pack q := by
    have hb := bounds hp
    have hc := bounds hq
    have h := Nat.mul_le_mul_left B (show p.1 - 1 + 1 ≤ q.1 - 1 by omega)
    rw [Nat.mul_add_one] at h
    have : n ≤ B := by dsimp [B]; omega
    dsimp [pack]
    omega
  have hsize : r k m * r k n = S.card := by
    rw [hcardA, hcardD, ← card_product]
    symm
    apply card_image_of_injOn
    intro p hp q hq he
    have heq : p.1 = q.1 := by
      rcases lt_trichotomy p.1 q.1 with h | h | h
      · exact ((before hp hq h).ne he).elim
      · exact h
      · exact ((before hq hp h).ne he.symm).elim
    apply Prod.ext heq
    dsimp [pack] at he
    rwa [heq, Nat.add_right_inj] at he
  rw [hsize]
  apply card_le_r
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    have hb := bounds hp
    have hw := Nat.mul_le_mul_left B (show p.1 - 1 ≤ m - 1 by omega)
    change pack p ∈ Icc 1 (B * (m - 1) + n)
    apply mem_Icc.mpr
    dsimp [pack]
    omega
  · rw [apFree_iff hk']
    rintro ⟨a, d, hd, hap⟩
    have hrep (i : ℕ) (hi : i < k) :
        ∃ p ∈ A ×ˢ D, B * (p.1 - 1) + p.2 = a + i * d := mem_image.mp (hap i hi)
    choose! p hp he using hrep
    have hb (i : ℕ) (hi : i < k) := bounds (hp i hi)
    have split := progression_in_digits (k := k) (n := n) (B := B) (a := a) (d := d)
      hk hn (by dsimp [B]; omega) hd (fun i => (p i).1 - 1) (fun i => (p i).2)
      (fun i hi => (hb i hi).2) he
    rcases split with ⟨t, ht, hx⟩ | ⟨t, ht, hy⟩
    · apply (apFree_iff hk').mp hfA
      refine ⟨(p 0).1, t, ht, fun i hi => ?_⟩
      have h0 := (hb 0 (by omega)).1
      have hi' := (hb i hi).1
      have hxi := hx i hi
      rw [show (p 0).1 + i * t = (p i).1 by omega]
      exact (mem_product.mp (hp i hi)).1
    · apply (apFree_iff hk').mp hfD
      refine ⟨(p 0).2, t, ht, fun i hi => ?_⟩
      rw [← hy i hi]
      exact (mem_product.mp (hp i hi)).2

/-- All points of a two-point interval are admissible for lengths at least three. -/
theorem two_le_r_two {k : ℕ} (hk : 3 ≤ k) : 2 ≤ r k 2 := by
  have hc : (Icc 1 2 : Finset ℕ).card = 2 := by decide
  rw [← hc]
  apply card_le_r (fun _ h => h)
  rw [apFree_iff (by omega)]
  rintro ⟨a, d, hd, h⟩
  have h0 : a ∈ Icc 1 2 := by simpa using h 0 (by omega)
  have h2 := h 2 (by omega)
  simp only [Finset.mem_coe, mem_Icc] at h0 h2
  omega

/-- Tripling the interval admits two copies of an extremizer. -/
theorem double_le_triple {k : ℕ} (hk : 3 ≤ k) (n : ℕ) : 2 * r k n ≤ r k (3 * n) := by
  rcases n with _ | n
  · obtain ⟨S, hs, _, hc⟩ := exists_maximizer (show 1 < k by omega) 0
    have : S.card ≤ 0 := by simpa using card_le_card hs
    simp [show r k 0 = 0 by omega]
  · have hb := product_bound (k := k) (m := 2) (n := n + 1) hk (by decide) (by omega)
    calc
      2 * r k (n + 1) ≤ r k 2 * r k (n + 1) := Nat.mul_le_mul_right _ (two_le_r_two hk)
      _ ≤ _ := hb
      _ ≤ _ := r_mono (by omega) (by simp; omega)

/-- A Mathlib Roth extremizer lives in `[0,m)`; translating by one aligns intervals. -/
lemma rothNumber_le_extremal {k : ℕ} (hk : 3 ≤ k) (m : ℕ) : rothNumberNat m ≤ r k m := by
  classical
  obtain ⟨D, hD, hcard, hf⟩ := rothNumberNat_spec m
  let S := D.map (addLeftEmbedding 1)
  have hsize : S.card = rothNumberNat m := by simpa [S] using hcard
  rw [← hsize]
  apply card_le_r
  · rintro z hz
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hz
    have hlt := mem_range.mp (hD hb)
    change 1 + b ∈ Icc 1 m
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [apFree_iff (by omega)]
    rintro ⟨a, d, hd, hap⟩
    have term (i : ℕ) (hi : i < k) : ∃ b ∈ D, 1 + b = a + i * d := mem_map.mp (hap i hi)
    obtain ⟨x, hx, ex⟩ := term 0 (by omega)
    obtain ⟨y, hy, ey⟩ := term 1 (by omega)
    obtain ⟨z, hz, ez⟩ := term 2 (by omega)
    simp only [zero_mul, one_mul, add_zero] at ex ey
    have eq := hf hx hy hz (show x + z = y + y by omega)
    omega

/-- A change at any base point is bounded by the same extremal modulus at scale N. -/
theorem increment_at_scale {k m h N : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) (hh : 1 ≤ h)
    (hscale : (2 * h - 1) * (m - 1) + h ≤ N) (x : ℕ) :
    r k m * (r k (x + h) - r k x) ≤ r k N := by
  have hsub := r_add_le (show 1 < k by omega) x h
  calc
    _ ≤ r k m * r k h := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := product_bound hk hm hh
    _ ≤ _ := r_mono (by omega) hscale

/-- An explicit relative error using Mathlib's formal Behrend bound. -/
theorem increment_behrend {k m h N : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) (hh : 1 ≤ h)
    (hscale : (2 * h - 1) * (m - 1) + h ≤ N) (x : ℕ) :
    (m : ℝ) * Real.exp (-4 * Real.sqrt (Real.log m)) * (r k (x + h) - (r k x : ℝ)) ≤ r k N := by
  have hmono : r k x ≤ r k (x + h) := r_mono (by omega) (Nat.le_add_right ..)
  rw [← Nat.cast_sub hmono]
  have hl : (m : ℝ) * Real.exp (-4 * Real.sqrt (Real.log m)) ≤ r k m :=
    (Behrend.roth_lower_bound (N := m)).trans (by exact_mod_cast rothNumber_le_extremal hk m)
  calc
    _ ≤ (r k m : ℝ) * (r k (x + h) - r k x : ℕ) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ ≤ _ := by exact_mod_cast increment_at_scale hk hm hh hscale x

/-- The normalized increment admits every exponent below one, uniformly in the base and k. -/
theorem subunit_power_modulus {k m h N : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) (hh : 1 ≤ h)
    (hscale : (2 * h - 1) * (m - 1) + h ≤ N) (x : ℕ) (ε : ℝ) (hε : 0 < ε) :
    (m : ℝ) ^ (1 - ε) * (r k (x + h) - (r k x : ℝ)) ≤ Real.exp (4 / ε) * r k N := by
  have hmr : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlog : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  set L := Real.sqrt (Real.log m)
  have hs : L ^ 2 = Real.log m := Real.sq_sqrt hlog
  have hyoung : 4 * L ≤ ε * Real.log m + 4 / ε := by
    have hsq := sq_nonneg (ε * L - 2)
    have hx : (4 * L - ε * Real.log m) * ε ≤ 4 := by rw [← hs]; nlinarith only [hsq]
    have := (le_div_iff₀ hε).mpr hx
    linarith
  have hpow : (m : ℝ) ^ (1 - ε) ≤ Real.exp (4 / ε) * ((m : ℝ) * Real.exp (-4 * L)) := by
    rw [Real.rpow_def_of_pos hmr]
    conv_rhs => rw [← Real.exp_log hmr, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hd := r_mono (show 1 < k by omega) (Nat.le_add_right x h)
  have hdiff : 0 ≤ (r k (x + h) : ℝ) - r k x := sub_nonneg.mpr (by exact_mod_cast hd)
  calc
    _ ≤ (Real.exp (4 / ε) * ((m : ℝ) * Real.exp (-4 * L))) *
        ((r k (x + h) : ℝ) - r k x) := mul_le_mul_of_nonneg_right hpow hdiff
    _ = Real.exp (4 / ε) * (((m : ℝ) * Real.exp (-4 * L)) *
        ((r k (x + h) : ℝ) - r k x)) := mul_assoc ..
    _ ≤ _ := mul_le_mul_of_nonneg_left (increment_behrend hk hm hh hscale x) (Real.exp_pos _).le

private theorem three_le_roth (N : ℕ) : r 3 N ≤ rothNumberNat N := by
  obtain ⟨S, hS, hf, hc⟩ := exists_maximizer (by decide : 1 < 3) N
  have hfree := (apFree_iff (by decide : 1 < 3)).mp hf
  have forward {a b c : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
      (hlt : a < b) (he : a + c = b + b) : False := by
    apply hfree
    refine ⟨a, b - a, by omega, fun i hi => ?_⟩
    interval_cases i
    · simpa using ha
    · simpa [show a + (b - a) = b by omega] using hb
    · rwa [show a + 2 * (b - a) = c by omega]
  have hs : ThreeAPFree (S : Set ℕ) := by
    intro a ha b hb c hc he
    rcases lt_trichotomy a b with h | h | h
    · exact (forward ha hb hc h he).elim
    · exact h
    · exact (forward hc hb ha (by omega) (by omega)).elim
  have heq : addRothNumber (Icc 1 N) = rothNumberNat N := by
    rw [← Finset.Ico_add_one_right_eq_Icc, addRothNumber_Ico]
    simp
  rw [hc, ← heq]
  exact hs.le_addRothNumber hS

/-- At a one-point increment the exponent one cannot hold with a universal constant, by Roth's theorem and infinitely many strict increases. -/
theorem unbounded_unit_slopes (C N₀ : ℕ) :
    ∃ n ≥ N₀, C * r 3 n < n * (r 3 (n + 1) - r 3 n) := by
  have hdensity := Asymptotics.isLittleO_iff_nat_mul_le.mp rothNumberNat_isLittleO_id (C + 1)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hdensity
  let T := max 2 (max M N₀)
  have hT : 2 ≤ T := le_max_left ..
  have hMN : M ≤ T := (le_max_left ..).trans (le_max_right ..)
  have hNT : N₀ ≤ T := (le_max_right ..).trans (le_max_right ..)
  have posT : 2 ≤ r 3 T := (two_le_r_two (by decide : 3 ≤ 3)).trans (r_mono (by decide) hT)
  have hjump : ∃ n ≥ T, r 3 n < r 3 (n + 1) := by
    by_contra! h
    have flat (n : ℕ) (hn : T ≤ n) : r 3 n ≤ r 3 T := by
      induction n, hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih => exact (h n hn).trans ih
    have hst := flat (3 * T) (by omega)
    have hg := double_le_triple (by decide : 3 ≤ 3) T
    omega
  obtain ⟨n, hn, inc⟩ := hjump
  refine ⟨n, hNT.trans hn, ?_⟩
  have hsmall := hM n (hMN.trans hn)
  simp only [Real.norm_natCast] at hsmall
  have small : (C + 1) * rothNumberNat n ≤ n := by exact_mod_cast hsmall
  have hR : (C + 1) * r 3 n ≤ n := (Nat.mul_le_mul_left _ (three_le_roth n)).trans small
  have hpos := posT.trans (r_mono (by decide : 1 < 3) hn)
  have hdiff : 1 ≤ r 3 (n + 1) - r 3 n := by omega
  have hlast : n ≤ n * (r 3 (n + 1) - r 3 n) := by simpa using Nat.mul_le_mul_left n hdiff
  rw [Nat.add_mul, Nat.one_mul] at hR
  omega

open Asymptotics Filter

namespace Interpolation

theorem iterated_growth (u : ℕ → ℕ) (hgrow : ∀ m, 2 * u m ≤ u (3 * m))
    (j m : ℕ) : 2 ^ j * u m ≤ u (3 ^ j * m) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      2 ^ (j + 1) * u m = 2 * (2 ^ j * u m) := by ring
      _ ≤ 2 * u (3 ^ j * m) := Nat.mul_le_mul_left _ ih
      _ ≤ u (3 * (3 ^ j * m)) := hgrow _
      _ = u (3 ^ (j + 1) * m) := by congr 1; ring

theorem increment_bound (u : ℕ → ℕ) (hu : Monotone u)
    (hsub : ∀ n m, u (n + m) ≤ u n + u m) (hgrow : ∀ m, 2 * u m ≤ u (3 * m))
    {n m j : ℕ} (hscale : 3 ^ j * m ≤ n) : 2 ^ j * (u (n + m) - u n) ≤ u n := by
  have hdiff : u (n + m) - u n ≤ u m := by have := hsub n m; omega
  calc
    2 ^ j * (u (n + m) - u n) ≤ 2 ^ j * u m := Nat.mul_le_mul_left _ hdiff
    _ ≤ u (3 ^ j * m) := iterated_growth u hgrow j m
    _ ≤ u n := hu hscale

theorem sublinear_shift_at {ι : Type*} {l : Filter ι} (u : ℕ → ℕ) (hu : Monotone u)
    (hsub : ∀ n m, u (n + m) ≤ u n + u m) (hgrow : ∀ m, 2 * u m ≤ u (3 * m))
    (b h : ι → ℕ) (hh : (fun i => (h i : ℝ)) =o[l] (fun i => (b i : ℝ))) :
    (fun i => (u (b i + h i) : ℝ)) ~[l] (fun i => (u (b i) : ℝ)) := by
  apply isLittleO_iff_nat_mul_le.mpr
  intro j
  filter_upwards [isLittleO_iff_nat_mul_le.mp hh (3 ^ j)] with i hi
  change ((3 ^ j : ℕ) : ℝ) * ‖(h i : ℝ)‖ ≤ ‖(b i : ℝ)‖ at hi
  simp only [Real.norm_natCast] at hi
  have hscale : 3 ^ j * h i ≤ b i := by exact_mod_cast hi
  have hinc : u (b i) ≤ u (b i + h i) := hu (Nat.le_add_right ..)
  change (j : ℝ) * ‖(u (b i + h i) : ℝ) - u (b i)‖ ≤ ‖(u (b i) : ℝ)‖
  rw [← Nat.cast_sub hinc, Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast (Nat.mul_le_mul_right _ j.lt_two_pow_self.le).trans
    (increment_bound u hu hsub hgrow hscale)

theorem grid_interpolation (u : ℕ → ℕ) (hu : Monotone u)
    (hsub : ∀ n m, u (n + m) ≤ u n + u m) (hgrow : ∀ m, 2 * u m ≤ u (3 * m))
    (b : ℕ → ℕ) (hb : ∀ n, b n ≤ n)
    (hgap : (fun n => ((n - b n : ℕ) : ℝ)) =o[atTop] (fun n => (b n : ℝ)))
    (g : ℕ → ℝ) (hmesh : (fun n => (u (b n) : ℝ)) ~[atTop] g) :
    (fun n => (u n : ℝ)) ~[atTop] g := by
  have h := sublinear_shift_at u hu hsub hgrow b (fun n => n - b n) hgap
  simpa only [Nat.add_sub_of_le (hb _)] using h.trans hmesh

theorem square_grid_gap :
    (fun n : ℕ => ((n - n.sqrt ^ 2 : ℕ) : ℝ)) =o[atTop]
      (fun n : ℕ => ((n.sqrt ^ 2 : ℕ) : ℝ)) := by
  apply isLittleO_iff_nat_mul_le.mpr
  intro j
  filter_upwards [eventually_ge_atTop ((2 * j) ^ 2)] with n hn
  have hj : 2 * j ≤ n.sqrt := Nat.le_sqrt'.mpr hn
  have hgap : n - n.sqrt ^ 2 ≤ 2 * n.sqrt := by
    have h := Nat.sqrt_le_add n
    rw [pow_two]
    omega
  have hbound : j * (n - n.sqrt ^ 2) ≤ n.sqrt ^ 2 := calc
    j * (n - n.sqrt ^ 2) ≤ j * (2 * n.sqrt) := Nat.mul_le_mul_left _ hgap
    _ = (2 * j) * n.sqrt := by ring
    _ ≤ n.sqrt * n.sqrt := Nat.mul_le_mul_right _ hj
    _ = _ := (pow_two _).symm
  simp only [Real.norm_natCast]
  exact_mod_cast hbound

theorem square_interpolation (u : ℕ → ℕ) (hu : Monotone u)
    (hsub : ∀ n m, u (n + m) ≤ u n + u m) (hgrow : ∀ m, 2 * u m ≤ u (3 * m)) :
    (fun n => (u n : ℝ)) ~[atTop] (fun n : ℕ => (u (n.sqrt ^ 2) : ℝ)) :=
  grid_interpolation u hu hsub hgrow (fun n => n.sqrt ^ 2) Nat.sqrt_le' square_grid_gap
    _ IsEquivalent.refl

theorem transfer_from_squares (u : ℕ → ℕ) (hu : Monotone u)
    (hsub : ∀ n m, u (n + m) ≤ u n + u m) (hgrow : ∀ m, 2 * u m ≤ u (3 * m))
    (f : ℕ → ℝ) (hsq : (fun j : ℕ => (u (j ^ 2) : ℝ)) ~[atTop] f) :
    (fun n => (u n : ℝ)) ~[atTop] (fun n : ℕ => f n.sqrt) := by
  have ht : Tendsto Nat.sqrt atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (k ^ 2)] with n hn
    exact Nat.le_sqrt'.mpr hn
  exact (square_interpolation u hu hsub hgrow).trans (hsq.comp_tendsto ht)

end Interpolation

/-- Extending an interval by a sublinear amount preserves its asymptotic. -/
theorem sublinear_extension {k : ℕ} (hk : 3 ≤ k) (b h : ℕ → ℕ)
    (hh : (fun i => (h i : ℝ)) =o[atTop] (fun i => (b i : ℝ))) :
    (fun i => (r k (b i + h i) : ℝ)) ~[atTop] (fun i => (r k (b i) : ℝ)) :=
  Interpolation.sublinear_shift_at (r k) (r_mono (by omega)) (r_add_le (by omega))
    (double_le_triple hk) b h hh

/-- A candidate proved on squares gives an explicit asymptotic evaluated at the last square. -/
theorem from_squares {k : ℕ} (hk : 3 ≤ k) (f : ℕ → ℝ)
    (hf : (fun j : ℕ => (r k (j ^ 2) : ℝ)) ~[atTop] f) :
    (fun N : ℕ => (r k N : ℝ)) ~[atTop] (fun N : ℕ => f N.sqrt) :=
  Interpolation.transfer_from_squares (r k) (r_mono (by omega)) (r_add_le (by omega))
    (double_le_triple hk) f hf

end Erdos142Event

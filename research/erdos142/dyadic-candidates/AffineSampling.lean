import Mathlib

/-! Exact two-point statistics for independent affine sampling over a finite field.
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

/-- Summed squared deviation, using exact pairwise independence of distinct sites. -/
theorem sum_square_centered (T : Finset F) (f : F → ℝ) (h : ∑ z, f z = 0) :
    ∑ u : F × F, (∑ x ∈ T, f (ev u x))^2 =
      T.card * (Fintype.card F * ∑ z : F, (f z)^2) := by
  classical
  have pair (x y : F) :
      ∑ u : F × F, f (ev u x) * f (ev u y) =
        if x=y then Fintype.card F * ∑ z : F, (f z)^2 else 0 := by
    split_ifs with eq
    · subst y
      calc
        _ = ∑ u : F × F, (f (ev u x))^2 := by simp only [pow_two]
        _ = _ := sum_one x (fun z => (f z)^2)
    · rw [sum_two eq, h, zero_mul]
  calc
    _ = ∑ u : F × F, ∑ x ∈ T, ∑ y ∈ T, f (ev u x) * f (ev u y) := by
      simp only [pow_two, sum_mul, mul_sum]
      congr 1
      funext u
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      exact mul_comm _ _
    _ = ∑ x ∈ T, ∑ y ∈ T, ∑ u : F × F, f (ev u x) * f (ev u y) := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := by simp [pair]

/-- Counting Chebyshev inequality in the unnormalized uniform sample space. -/
theorem large_deviations (T : Finset F) (f : F → ℝ) (h : ∑ z, f z = 0)
    (a : ℝ) (ha : 0 ≤ a) :
    ((univ.filter fun u : F × F => a ≤ |∑ x ∈ T, f (ev u x)|).card : ℝ) * a^2 ≤
      T.card * (Fintype.card F * ∑ z : F, (f z)^2) := by
  classical
  let bad := univ.filter fun u : F × F => a ≤ |∑ x ∈ T, f (ev u x)|
  change (bad.card : ℝ) * a^2 ≤ _
  calc
    _ = ∑ _u ∈ bad, a^2 := by simp
    _ ≤ ∑ u ∈ bad, (∑ x ∈ T, f (ev u x))^2 := by
      apply sum_le_sum
      intro u hu
      have hb := (mem_filter.mp hu).2
      change a ≤ |∑ x ∈ T, f (ev u x)| at hb
      simpa only [sq_abs] using pow_le_pow_left₀ ha hb 2
    _ ≤ ∑ u : F × F, (∑ x ∈ T, f (ev u x))^2 := by
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := sum_square_centered T f h

noncomputable def indicator (S : Finset F) (x : F) : ℝ := by
  classical
  exact if x∈S then 1 else 0

omit [Field F] in
theorem sum_indicator (S : Finset F) : ∑ x : F, indicator S x = (S.card : ℝ) := by
  classical
  simp [indicator]

theorem centered_indicator (S : Finset F) :
    ∑ x : F, (indicator S x - (S.card : ℝ) / Fintype.card F) = 0 := by
  classical
  have hp : (Fintype.card F : ℝ) ≠ 0 := by positivity
  simp [sum_sub_distrib, sum_indicator]
  field_simp
  ring

theorem indicator_energy (S : Finset F) :
    ∑ x : F, (indicator S x - (S.card : ℝ) / Fintype.card F)^2 ≤ (S.card : ℝ) := by
  classical
  let b := (S.card : ℝ) / Fintype.card F
  have hp : (Fintype.card F : ℝ) ≠ 0 := by positivity
  have hmean : (Fintype.card F : ℝ) * b = S.card := by
    dsimp [b]
    field_simp
  have hs (x : F) : (indicator S x)^2 = indicator S x := by
    unfold indicator
    split_ifs <;> norm_num
  calc
    _ = ∑ x : F, (indicator S x - (2*b)*indicator S x + b^2) := by
      apply sum_congr rfl
      intro x _
      change (indicator S x-b)^2 = _
      nlinarith [hs x]
    _ = S.card - (2*b)*S.card + Fintype.card F * b^2 := by
      simp [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_indicator]
    _ ≤ _ := by
      nlinarith [mul_nonneg (show 0 ≤ (Fintype.card F : ℝ) by positivity) (sq_nonneg b),
        congrArg (fun z : ℝ => z*b) hmean]

/-- At most the usual Chebyshev fraction of random affine maps have far fewer
intersections than expected on a fixed test set. -/
theorem weak_intersections (T S : Finset F) :
    let b := (S.card : ℝ) / Fintype.card F
    let mu := (T.card : ℝ) * b
    ((univ.filter fun u : F × F => (∑ x ∈ T, indicator S (ev u x)) ≤ mu/2).card : ℝ) *
      (mu/2)^2 ≤ T.card * (Fintype.card F * (S.card : ℝ)) := by
  classical
  intro b mu
  let f := fun z : F => indicator S z - b
  have hf : ∑ z : F, f z = 0 := centered_indicator S
  have hmu : 0 ≤ mu/2 := by dsimp [mu,b]; positivity
  have hb : (univ.filter fun u : F × F =>
      (∑ x ∈ T, indicator S (ev u x)) ≤ mu/2) ⊆
      (univ.filter fun u : F × F => mu/2 ≤ |∑ x ∈ T, f (ev u x)|) := by
    intro u hu
    have h := (mem_filter.mp hu).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hh : (∑ x ∈ T, f (ev u x)) = (∑ x ∈ T, indicator S (ev u x))-mu := by
      simp [f,mu,sum_sub_distrib]
    rw [hh]
    exact (by linarith : mu/2 ≤ -((∑ x ∈ T, indicator S (ev u x))-mu)).trans (neg_le_abs _)
  have hcount := Finset.card_le_card hb
  have hr := large_deviations T f hf _ hmu
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcount) (sq_nonneg _)
    _ ≤ _ := hr
    _ ≤ _ := by
      gcongr
      exact indicator_energy S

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
#print axioms Erdos142AffineSampling.weak_intersections
#print axioms Erdos142AffineSampling.sum_self_shift
#print axioms Erdos142AffineSampling.sum_zero_shift
#print axioms Erdos142AffineSampling.sum_independent_shift

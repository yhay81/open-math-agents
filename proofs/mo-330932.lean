import OMAStatements.S_mo_330932
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring

private theorem coeff_mul_one_add_X {R : Type*} [CommRing R] (q : Polynomial R) :
    (∀ j : ℕ, ((1 + Polynomial.X) * q).coeff (j + 1) = q.coeff (j + 1) + q.coeff j) ∧
    ((1 + Polynomial.X) * q).coeff 0 = q.coeff 0 := by
  constructor
  · intro j
    rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul]
  · rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, add_zero]

private theorem coeff_eq_of_X_pow_dvd {R : Type*} [CommRing R] {m : ℕ} {f : Polynomial R}
    (h : Polynomial.X ^ (m + 1) ∣ f) {j : ℕ} (hj : j ≤ m) : f.coeff j = 0 := by
  rcases h with ⟨r, rfl⟩
  rw [Polynomial.coeff_X_pow_mul']
  rw [if_neg (by omega)]

private theorem inv_one_add_X_coeff {R : Type*} [CommRing R] (m : ℕ) (q : Polynomial R)
    (h : Polynomial.X ^ (m + 1) ∣ (1 + Polynomial.X) * q - 1) :
    ∀ j : ℕ, j ≤ m → q.coeff j = (-1 : R) ^ j := by
  intro j
  induction j with
  | zero =>
    intro hj
    have h0 := coeff_eq_of_X_pow_dvd h hj
    rw [Polynomial.coeff_sub, (coeff_mul_one_add_X q).2, Polynomial.coeff_one_zero] at h0
    simp only [pow_zero]
    exact sub_eq_zero.mp h0
  | succ j ih =>
    intro hj
    have hstep := coeff_eq_of_X_pow_dvd h hj
    rw [Polynomial.coeff_sub, (coeff_mul_one_add_X q).1, Polynomial.coeff_one] at hstep
    simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero] at hstep
    have hij := ih (Nat.le_of_succ_le hj)
    rw [hij] at hstep
    have hneg : q.coeff (j + 1) = -((-1 : R) ^ j) := eq_neg_of_add_eq_zero_left hstep
    rw [hneg, pow_succ]
    ring

private theorem trunc_geom_dvd {R : Type*} [CommRing R] (m : ℕ) :
    Polynomial.X ^ (m + 1) ∣
      (1 + Polynomial.X) *
        (∑ j ∈ Finset.range (m + 1), Polynomial.C ((-1 : R) ^ j) * Polynomial.X ^ j) - 1 := by
  refine ⟨Polynomial.C ((-1 : R) ^ m), ?_⟩
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h1 : (1 + Polynomial.X) *
        (∑ j ∈ Finset.range (m + 1), Polynomial.C ((-1 : R) ^ j) * Polynomial.X ^ j) =
        Polynomial.X ^ (m + 1) * Polynomial.C ((-1 : R) ^ m) + 1 :=
      eq_add_of_sub_eq ih
    rw [h1]
    have hpow : Polynomial.C ((-1 : R) ^ (m + 1)) = -Polynomial.C ((-1 : R) ^ m) := by
      rw [pow_succ, mul_neg, mul_one, map_neg]
    rw [hpow]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_330932.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m q h
    have hc := inv_one_add_X_coeff m q h
    refine ⟨hc, ?_⟩
    have hm : q.coeff m ≠ 0 := by
      rw [hc m le_rfl]
      exact pow_ne_zero m (by decide : (-1 : ℤ) ≠ 0)
    exact Polynomial.le_natDegree_of_ne_zero hm
  · intro m
    dsimp only
    refine ⟨trunc_geom_dvd m, ?_⟩
    set q₀ : Polynomial ℤ :=
      ∑ j ∈ Finset.range (m + 1), Polynomial.C ((-1 : ℤ) ^ j) * Polynomial.X ^ j
    have hle : q₀.natDegree ≤ m := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => ?_)
      simp only [q₀, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
      refine Finset.sum_eq_zero (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      rw [if_neg (by omega)]
    have hge : m ≤ q₀.natDegree := by
      have hm : q₀.coeff m ≠ 0 := by
        simp only [q₀, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single m]
        · simp [pow_ne_zero m (by decide : (-1 : ℤ) ≠ 0)]
        · intro j _ hne; rw [if_neg (Ne.symm hne)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnot
      exact Polynomial.le_natDegree_of_ne_zero hm
    omega
  · intro n q h
    have hc : ∀ j : ℕ, j ≤ n → q.coeff j = 1 := by
      intro j hj
      rw [inv_one_add_X_coeff n q h j hj]
      have hneg1 : (-1 : ZMod 2) = 1 := by decide
      rw [hneg1, one_pow]
    refine ⟨hc, ?_⟩
    have hn : q.coeff n ≠ 0 := by
      rw [hc n le_rfl]
      decide
    exact Polynomial.le_natDegree_of_ne_zero hn
  · intro n
    dsimp only
    have hneg1 : (-1 : ZMod 2) = 1 := by decide
    have hqeq : (∑ j ∈ Finset.range (n + 1), (Polynomial.X : Polynomial (ZMod 2)) ^ j) =
        ∑ j ∈ Finset.range (n + 1), Polynomial.C ((-1 : ZMod 2) ^ j) * Polynomial.X ^ j := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hneg1, one_pow, map_one, one_mul]
    refine ⟨hqeq ▸ trunc_geom_dvd n, ?_⟩
    set q₁ : Polynomial (ZMod 2) := ∑ j ∈ Finset.range (n + 1), Polynomial.X ^ j
    have hle : q₁.natDegree ≤ n := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => ?_)
      simp only [q₁, Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow]
      refine Finset.sum_eq_zero (fun j hj => ?_)
      rw [Finset.mem_range] at hj
      rw [if_neg (by omega)]
    have hge : n ≤ q₁.natDegree := by
      have hn : q₁.coeff n ≠ 0 := by
        simp only [q₁, Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single n]
        · simp; decide
        · intro j _ hne; rw [if_neg (Ne.symm hne)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
      exact Polynomial.le_natDegree_of_ne_zero hn
    omega

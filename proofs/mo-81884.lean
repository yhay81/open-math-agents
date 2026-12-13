import OMAStatements.S_mo_81884
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Polynomial WeierstrassCurve

private lemma no_rat_sq_five (r : ℚ) : r ^ 2 ≠ 5 := by
  intro h
  have h1 : (r.num : ℚ) ^ 2 = 5 * (r.den : ℚ) ^ 2 := by
    have hr : (r.num : ℚ) = r * (r.den : ℚ) := by rw [Rat.mul_den_eq_num]
    calc (r.num : ℚ) ^ 2 = (r * (r.den : ℚ)) ^ 2 := by rw [hr]
      _ = r ^ 2 * (r.den : ℚ) ^ 2 := by ring
      _ = 5 * (r.den : ℚ) ^ 2 := by rw [h]
  have h2 : r.num ^ 2 = 5 * (r.den : ℤ) ^ 2 := by exact_mod_cast h1
  have h3 : r.num.natAbs ^ 2 = 5 * r.den ^ 2 := by
    have habs := congrArg Int.natAbs h2
    simp only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] at habs
    simpa using habs
  have h5_num : 5 ∣ r.num.natAbs :=
    Nat.Prime.dvd_of_dvd_pow Nat.prime_five ⟨r.den ^ 2, h3⟩
  rcases h5_num with ⟨k, hk⟩
  have h5_den2 : 5 ∣ r.den ^ 2 := by
    refine ⟨k ^ 2, ?_⟩
    have h25 : (5 * k) ^ 2 = 5 * (5 * k ^ 2) := by ring
    rw [hk, h25] at h3
    omega
  have h5_den : 5 ∣ r.den :=
    Nat.Prime.dvd_of_dvd_pow Nat.prime_five h5_den2
  have hcop : Nat.Coprime r.num.natAbs r.den := r.reduced
  have h5_one : 5 ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd ⟨k, hk⟩ h5_den
  omega

private lemma irreducible_X_sq_sub_five : Irreducible ((X : Polynomial ℚ) ^ 2 - C 5) := by
  set f : Polynomial ℚ := X ^ 2 - C 5
  have hdeg : f.natDegree = 2 := by
    have h1 : ((X : Polynomial ℚ) ^ 2).natDegree = 2 := natDegree_X_pow 2
    have h2 : (C (5 : ℚ)).natDegree = 0 := natDegree_C 5
    rw [show f = X ^ 2 - C 5 from rfl, natDegree_sub_eq_left_of_natDegree_lt (by omega)]
    exact h1
  have hf0 : f ≠ 0 := fun h0 => by rw [h0, natDegree_zero] at hdeg; omega
  have hno_root : ∀ r : ℚ, f.eval r ≠ 0 := by
    intro r hr
    apply no_rat_sq_five r
    simp only [f, eval_sub, eval_pow, eval_X, eval_C] at hr
    exact sub_eq_zero.mp hr
  refine ⟨fun hu => by have := natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro p q hpq
  have hp0 : p ≠ 0 := fun h => hf0 (by rw [hpq, h, zero_mul])
  have hq0 : q ≠ 0 := fun h => hf0 (by rw [hpq, h, mul_zero])
  have hsum : p.natDegree + q.natDegree = 2 := by
    rw [← natDegree_mul hp0 hq0, ← hpq, hdeg]
  by_cases hp_zero : p.natDegree = 0
  · left
    rw [eq_C_of_natDegree_eq_zero hp_zero]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h0 => hp0 (by
      rw [eq_C_of_natDegree_eq_zero hp_zero, h0, map_zero])))
  · by_cases hq_zero : q.natDegree = 0
    · right
      rw [eq_C_of_natDegree_eq_zero hq_zero]
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h0 => hq0 (by
        rw [eq_C_of_natDegree_eq_zero hq_zero, h0, map_zero])))
    · exfalso
      have hp1 : p.natDegree = 1 := by omega
      have hlc : p.coeff 1 ≠ 0 := by
        rw [← hp1]
        exact leadingCoeff_ne_zero.mpr hp0
      let r : ℚ := -(p.coeff 0) / p.coeff 1
      have hr : p.eval r = 0 := by
        rw [eval_eq_sum_range, hp1, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_zero, zero_add]
        simp only [pow_zero, mul_one, pow_one, r]
        field_simp [hlc]
        ring
      apply hno_root r
      rw [hpq, eval_mul, hr, zero_mul]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_81884.main) := by
  intro h
  let E₁ : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩
  let E₂ : WeierstrassCurve ℚ := ⟨0, 0, 0, -25, 0⟩
  have hΔ1 : E₁.Δ = 64 := by
    simp [E₁, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  have hΔ2 : E₂.Δ = 64 * 5 ^ 6 := by
    simp [E₂, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  have hE1 : E₁.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, hΔ1]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hE2 : E₂.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, hΔ2]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hiso : ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L)
      (C : WeierstrassCurve.VariableChange L),
      C • E₁.baseChange L = E₂.baseChange L := by
    let f : Polynomial ℚ := X ^ 2 - C 5
    have hf_irr : Irreducible f := irreducible_X_sq_sub_five
    have : Fact (Irreducible f) := ⟨hf_irr⟩
    let L := AdjoinRoot f
    let α : L := AdjoinRoot.root f
    have hα2 : α ^ 2 = 5 := by
      have hroot : aeval α f = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      simp only [f, map_sub, map_pow, aeval_X, map_ofNat] at hroot
      exact sub_eq_zero.mp hroot
    have hα0 : α ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num)] at hα2
      have h5 : algebraMap ℚ L 5 = 0 := by simpa using hα2.symm
      have h5' : (5 : ℚ) = 0 := (algebraMap ℚ L).injective (by simpa using h5)
      norm_num at h5'
    let u : Lˣ := (Units.mk0 α hα0)⁻¹
    let C : WeierstrassCurve.VariableChange L := ⟨u, 0, 0, 0⟩
    have hfin : FiniteDimensional ℚ L := by
      have hpb := AdjoinRoot.powerBasis hf_irr.ne_zero
      exact hpb.finite
    refine ⟨L, inferInstance, inferInstance, hfin, C, ?_⟩
    ext
    · simp [C, E₁, E₂, WeierstrassCurve.variableChange_a₁, WeierstrassCurve.baseChange]
    · simp [C, E₁, E₂, WeierstrassCurve.variableChange_a₂, WeierstrassCurve.baseChange]
    · simp [C, E₁, E₂, WeierstrassCurve.variableChange_a₃, WeierstrassCurve.baseChange]
    · simp only [C, u, E₁, E₂, WeierstrassCurve.variableChange_a₄, WeierstrassCurve.baseChange,
        WeierstrassCurve.map, inv_inv, Units.val_mk0, map_zero, map_neg, map_one, map_ofNat,
        mul_zero, zero_mul, add_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0)]
      have hα4 : α ^ 4 = 25 := by
        calc α ^ 4 = (α ^ 2) ^ 2 := by ring
          _ = 5 ^ 2 := by rw [hα2]
          _ = 25 := by norm_num
      rw [hα4]
      ring
    · simp [C, E₁, E₂, WeierstrassCurve.variableChange_a₆, WeierstrassCurve.baseChange]
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hgood1 : ∃ C₁ : WeierstrassCurve.VariableChange ℚ, padicValRat 5 (C₁ • E₁).Δ = 0 := by
    refine ⟨1, ?_⟩
    rw [one_smul, hΔ1]
    have h64 : (64 : ℚ) = ((64 : ℕ) : ℚ) := by norm_num
    rw [h64, padicValRat.of_nat, Nat.cast_eq_zero]
    exact padicValNat.eq_zero_of_not_dvd (by decide)
  obtain ⟨C₂, hgood2⟩ := h E₁ E₂ hE1 hE2 hiso 5 Nat.prime_five hgood1
  rw [WeierstrassCurve.variableChange_Δ, hΔ2] at hgood2
  have hu0 : ((C₂.u⁻¹ : ℚˣ) : ℚ) ≠ 0 := Units.ne_zero _
  have h64_0 : (64 : ℚ) ≠ 0 := by norm_num
  have h5_0 : (5 : ℚ) ^ 6 ≠ 0 := by norm_num
  rw [padicValRat.mul (pow_ne_zero 12 hu0) (mul_ne_zero h64_0 h5_0),
    padicValRat.pow,
    padicValRat.mul h64_0 h5_0,
    padicValRat.pow] at hgood2
  have hv5 : padicValRat 5 (5 : ℚ) = 1 := by
    have h5 : (5 : ℚ) = ((5 : ℕ) : ℚ) := by norm_num
    rw [h5, padicValRat.self (by norm_num)]
  have hv64 : padicValRat 5 (64 : ℚ) = 0 := by
    have h64 : (64 : ℚ) = ((64 : ℕ) : ℚ) := by norm_num
    rw [h64, padicValRat.of_nat, Nat.cast_eq_zero]
    exact padicValNat.eq_zero_of_not_dvd (by decide)
  rw [hv64, hv5] at hgood2
  omega

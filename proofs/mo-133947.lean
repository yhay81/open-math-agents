import OMAStatements.S_mo_133947
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.Basic

open Polynomial

private lemma derivative_pow_prime_eq_zero {k₀ : Type} [Field k₀] (p : ℕ) [CharP k₀ p]
    (f : k₀[X]) : Polynomial.derivative (f ^ p) = 0 := by
  rw [Polynomial.derivative_pow, CharP.cast_eq_zero, map_zero, zero_mul, zero_mul]

theorem OMA.solution : type_of% @OMA.S_mo_133947.main := by
  intro k₀ _ p hp _ hp2
  have hp_pos : 0 < p := hp.out.pos
  constructor
  · -- Part 1: V(k₀(t)) = {(0, 0)} via formal differentiation d/dt
    intro x y hxy
    by_cases hx : x = 0
    · refine ⟨hx, ?_⟩
      rw [hx, zero_pow (Nat.ne_of_gt hp_pos), mul_zero, sub_zero] at hxy
      exact eq_zero_of_pow_eq_zero hxy
    · exfalso
      set a : k₀[X] := x.num
      set b : k₀[X] := x.denom
      set c : k₀[X] := y.num
      set d : k₀[X] := y.denom
      have hb0 : b ≠ 0 := RatFunc.denom_ne_zero x
      have hd0 : d ≠ 0 := RatFunc.denom_ne_zero y
      have hcop : IsCoprime a b := RatFunc.isCoprime_num_denom x
      have hx_eq : x = algebraMap k₀[X] (RatFunc k₀) a / algebraMap k₀[X] (RatFunc k₀) b :=
        (RatFunc.num_div_denom x).symm
      have hy_eq : y = algebraMap k₀[X] (RatFunc k₀) c / algebraMap k₀[X] (RatFunc k₀) d :=
        (RatFunc.num_div_denom y).symm
      have ha0 : a ≠ 0 := by
        intro ha
        apply hx
        rw [hx_eq, ha, map_zero, zero_div]
      have hbK : algebraMap k₀[X] (RatFunc k₀) b ≠ 0 :=
        fun h => hb0 (IsFractionRing.injective k₀[X] (RatFunc k₀) (by simpa using h))
      have hdK : algebraMap k₀[X] (RatFunc k₀) d ≠ 0 :=
        fun h => hd0 (IsFractionRing.injective k₀[X] (RatFunc k₀) (by simpa using h))
      have hpolyK :
          algebraMap k₀[X] (RatFunc k₀) (c ^ p * b ^ p) =
          algebraMap k₀[X] (RatFunc k₀) (a * b ^ (p - 1) * d ^ p - Polynomial.X * a ^ p * d ^ p) := by
        set A : RatFunc k₀ := algebraMap k₀[X] (RatFunc k₀) a
        set B : RatFunc k₀ := algebraMap k₀[X] (RatFunc k₀) b
        set C : RatFunc k₀ := algebraMap k₀[X] (RatFunc k₀) c
        set D : RatFunc k₀ := algebraMap k₀[X] (RatFunc k₀) d
        set T : RatFunc k₀ := algebraMap k₀[X] (RatFunc k₀) Polynomial.X
        have h1 : (C / D) ^ p = A / B - T * (A / B) ^ p := by
          simpa [A, B, C, D, T, RatFunc.algebraMap_X] using (hx_eq ▸ hy_eq ▸ hxy)
        have hBp : B ^ p ≠ 0 := pow_ne_zero p hbK
        have hDp : D ^ p ≠ 0 := pow_ne_zero p hdK
        have hBp_split : B ^ p = B * B ^ (p - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hp_pos]
        simp only [map_sub, map_mul, map_pow]
        change C ^ p * B ^ p = A * B ^ (p - 1) * D ^ p - T * A ^ p * D ^ p
        rw [div_pow, div_pow] at h1
        have h2 := congrArg (· * (B ^ p * D ^ p)) h1
        have hL : C ^ p / D ^ p * (B ^ p * D ^ p) = C ^ p * B ^ p := by
          field_simp [hDp]
        have hR : (A / B - T * (A ^ p / B ^ p)) * (B ^ p * D ^ p) =
            A * B ^ (p - 1) * D ^ p - T * A ^ p * D ^ p := by
          rw [sub_mul]
          have hR1 : A / B * (B ^ p * D ^ p) = A * B ^ (p - 1) * D ^ p := by
            rw [hBp_split]; field_simp [hbK]
          have hR2 : T * (A ^ p / B ^ p) * (B ^ p * D ^ p) = T * A ^ p * D ^ p := by
            field_simp [hBp]
          rw [hR1, hR2]
        rw [hL, hR] at h2
        exact h2
      have hpoly : c ^ p * b ^ p = a * b ^ (p - 1) * d ^ p - Polynomial.X * a ^ p * d ^ p :=
        IsFractionRing.injective k₀[X] (RatFunc k₀) hpolyK
      have hder := congrArg Polynomial.derivative hpoly
      have hlhs : Polynomial.derivative (c ^ p * b ^ p) = 0 := by
        rw [Polynomial.derivative_mul, derivative_pow_prime_eq_zero p c,
          derivative_pow_prime_eq_zero p b, zero_mul, mul_zero, add_zero]
      have hpm1 : Polynomial.C ((p - 1 : ℕ) : k₀) = -1 := by
        have hcast : ((p - 1 : ℕ) : k₀) + 1 = (p : k₀) := by
          rw [← Nat.cast_succ]; congr 1; omega
        rw [CharP.cast_eq_zero k₀ p] at hcast
        have hneg : ((p - 1 : ℕ) : k₀) = -1 := eq_neg_of_add_eq_zero_left hcast
        rw [hneg, map_neg, map_one]
      have hrhs : Polynomial.derivative (a * b ^ (p - 1) * d ^ p - Polynomial.X * a ^ p * d ^ p) =
          ((Polynomial.derivative a * b - a * Polynomial.derivative b) * b ^ (p - 2) - a ^ p) * d ^ p := by
        have hb_split : b ^ (p - 1) = b * b ^ (p - 2) := by
          have : p - 1 = (p - 2) + 1 := by omega
          rw [this, pow_succ']
        have hsub2 : p - 1 - 1 = p - 2 := by omega
        rw [Polynomial.derivative_sub,
          Polynomial.derivative_mul, derivative_pow_prime_eq_zero p d, mul_zero, add_zero,
          Polynomial.derivative_mul, Polynomial.derivative_pow, hpm1, hsub2,
          Polynomial.derivative_mul, derivative_pow_prime_eq_zero p d, mul_zero, add_zero,
          Polynomial.derivative_mul, Polynomial.derivative_X, derivative_pow_prime_eq_zero p a,
          mul_zero, add_zero, one_mul, hb_split]
        ring
      rw [hlhs, hrhs] at hder
      have hdp0 : d ^ p ≠ 0 := pow_ne_zero p hd0
      have hmain : (Polynomial.derivative a * b - a * Polynomial.derivative b) * b ^ (p - 2) = a ^ p := by
        have hzero : (Polynomial.derivative a * b - a * Polynomial.derivative b) * b ^ (p - 2) - a ^ p = 0 :=
          (mul_eq_zero.mp hder.symm).resolve_right hdp0
        exact sub_eq_zero.mp hzero
      have hb_dvd : b ∣ a ^ p := by
        have hsplit : b ^ (p - 2) = b * b ^ (p - 3) := by
          have : p - 2 = (p - 3) + 1 := by omega
          rw [this, pow_succ']
        rw [hsplit] at hmain
        exact ⟨(Polynomial.derivative a * b - a * Polynomial.derivative b) * b ^ (p - 3), by
          rw [← hmain]; ring⟩
      have hcop_pow : IsCoprime (a ^ p) b := hcop.pow_left
      have hb_unit : IsUnit b := by
        rcases hcop_pow with ⟨u, v, huv⟩
        rcases hb_dvd with ⟨w, hw⟩
        refine isUnit_iff_exists_inv.mpr ⟨u * w + v, ?_⟩
        calc
          b * (u * w + v) = u * (b * w) + v * b := by ring
          _ = u * a ^ p + v * b := by rw [← hw]
          _ = 1 := huv
      have hdeg_b : b.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hb_unit
      have hder_b : Polynomial.derivative b = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg_b, Polynomial.derivative_C]
      rw [hder_b, mul_zero, sub_zero] at hmain
      have hdeg_lhs : (Polynomial.derivative a * b * b ^ (p - 2)).natDegree < a.natDegree * p := by
        have h1 : (Polynomial.derivative a * b * b ^ (p - 2)).natDegree ≤
            (Polynomial.derivative a).natDegree := by
          calc
            (Polynomial.derivative a * b * b ^ (p - 2)).natDegree
                ≤ (Polynomial.derivative a * b).natDegree + (b ^ (p - 2)).natDegree :=
                  Polynomial.natDegree_mul_le
            _ ≤ (Polynomial.derivative a).natDegree + b.natDegree + (p - 2) * b.natDegree := by
                  gcongr
                  · exact Polynomial.natDegree_mul_le
                  · exact Polynomial.natDegree_pow_le
            _ = (Polynomial.derivative a).natDegree := by rw [hdeg_b]; omega
        by_cases hda : a.natDegree = 0
        · exfalso
          have hder_a : Polynomial.derivative a = 0 := by
            rw [Polynomial.eq_C_of_natDegree_eq_zero hda, Polynomial.derivative_C]
          rw [hder_a, zero_mul, zero_mul] at hmain
          exact pow_ne_zero p ha0 hmain.symm
        · have h2 : (Polynomial.derivative a).natDegree < a.natDegree :=
            Polynomial.natDegree_derivative_lt hda
          have h3 : a.natDegree ≤ a.natDegree * p :=
            Nat.le_mul_of_pos_right _ hp_pos
          omega
      have hdeg_rhs : (a ^ p).natDegree = a.natDegree * p := by
        rw [Polynomial.natDegree_pow, mul_comm]
      rw [hmain, hdeg_rhs] at hdeg_lhs
      exact lt_irrefl _ hdeg_lhs
  · -- Part 2: Over any L / k with α^p = t, V(L) ≃ L via u ↦ (u^p, u - α * u^p)
    intro L _ _ α hα
    have _ : CharP (RatFunc k₀) p :=
      (RingHom.charP_iff_charP (algebraMap k₀ (RatFunc k₀)) p).mp inferInstance
    have _ : CharP L p :=
      (RingHom.charP_iff_charP (algebraMap (RatFunc k₀) L) p).mp inferInstance
    refine ⟨{
      toFun := fun u => ⟨(u ^ p, u - α * u ^ p), by
        dsimp only
        rw [sub_pow_char, mul_pow, hα]⟩
      invFun := fun q => q.1.2 + α * q.1.1
      left_inv := fun u => by dsimp only; ring
      right_inv := fun q => by
        apply Subtype.ext
        have hq : q.1.2 ^ p = q.1.1 - algebraMap (RatFunc k₀) L RatFunc.X * q.1.1 ^ p := q.2
        have hup : (q.1.2 + α * q.1.1) ^ p = q.1.1 := by
          rw [add_pow_char, mul_pow, hα, hq]
          ring
        apply Prod.ext
        · exact hup
        · dsimp only; rw [hup]; ring }⟩

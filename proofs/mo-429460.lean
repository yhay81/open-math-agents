import OMAStatements.S_mo_429460
import Mathlib

open OMA.S_mo_429460 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_429460.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro q e hq he hcop
    intro m
    let u : (ZMod e)ˣ := ZMod.unitOfCoprime q hcop
    haveI : NeZero e := ⟨by omega⟩
    have hm_eq : m = orderOf u := by
      change orderOf (q : ZMod e) = orderOf u
      exact @orderOf_units _ _ u
    have hpos : 0 < orderOf u := orderOf_pos u
    have h1 : 1 ≤ m := by rw [hm_eq]; exact hpos
    refine ⟨h1, ?_⟩
    have hpow_u : u ^ m = 1 := by rw [hm_eq]; exact pow_orderOf_eq_one u
    have hpow_z : ((q ^ m : ℕ) : ZMod e) = 1 := by
      have := congr_arg Units.val hpow_u
      simpa [u, Units.val_pow_eq_pow_val] using this
    have hq_ge : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
    have hsub : ((q ^ m - 1 : ℕ) : ZMod e) = 0 := by
      rw [Nat.cast_sub hq_ge, hpow_z, Nat.cast_one, sub_self]
    exact (ZMod.natCast_eq_zero_iff (q ^ m - 1) e).mp hsub
  · intro K _ p hp
    intro R xbar mulX mulXp
    have hp_split : (X : K[X]) ^ p = X * X ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by omega]
      rw [pow_add, pow_one]
    have hp_split' : (X : K[X]) ^ p = X ^ (p - 1) * X := by
      rw [hp_split, mul_comm]
    have hX_ne : (X : K[X]) ≠ 0 := Polynomial.X_ne_zero
    have hXp_ne : (X : K[X]) ^ (p - 1) ≠ 0 := pow_ne_zero _ hX_ne
    constructor
    · ext z
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
      constructor
      · intro hz
        have hmem : X * f ∈ Ideal.span {(X : K[X]) ^ p} := by
          have : Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ p}) (X * f) = 0 := hz
          exact Ideal.Quotient.eq_zero_iff_mem.mp this
        rw [Ideal.mem_span_singleton, hp_split] at hmem
        obtain ⟨g, hg⟩ := hmem
        have hdvd : (X : K[X]) ^ (p - 1) ∣ f := ⟨g, mul_left_cancel₀ hX_ne (by
          calc X * f = X * X ^ (p - 1) * g := hg
            _ = X * (X ^ (p - 1) * g) := by ring)⟩
        obtain ⟨q, rfl⟩ := hdvd
        refine ⟨Ideal.Quotient.mk _ q, ?_⟩
        change Ideal.Quotient.mk _ (X ^ (p - 1)) * Ideal.Quotient.mk _ q =
          Ideal.Quotient.mk _ (X ^ (p - 1) * q)
        exact (map_mul _ _ _).symm
      · rintro ⟨w, hw⟩
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective w
        have : mulX (mulXp (Ideal.Quotient.mk _ g)) = 0 := by
          change Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ p}) (X * (X ^ (p - 1) * g)) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hp_split]
          exact ⟨g, by ring⟩
        rwa [hw] at this
    · ext z
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
      constructor
      · intro hz
        have hmem : X ^ (p - 1) * f ∈ Ideal.span {(X : K[X]) ^ p} := by
          have : Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ p}) (X ^ (p - 1) * f) = 0 := hz
          exact Ideal.Quotient.eq_zero_iff_mem.mp this
        rw [Ideal.mem_span_singleton, hp_split'] at hmem
        obtain ⟨g, hg⟩ := hmem
        have hdvd : (X : K[X]) ∣ f := ⟨g, mul_left_cancel₀ hXp_ne (by
          calc X ^ (p - 1) * f = X ^ (p - 1) * X * g := hg
            _ = X ^ (p - 1) * (X * g) := by ring)⟩
        obtain ⟨q, rfl⟩ := hdvd
        refine ⟨Ideal.Quotient.mk _ q, ?_⟩
        change Ideal.Quotient.mk _ X * Ideal.Quotient.mk _ q =
          Ideal.Quotient.mk _ (X * q)
        exact (map_mul _ _ _).symm
      · rintro ⟨w, hw⟩
        obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective w
        have : mulXp (mulX (Ideal.Quotient.mk _ g)) = 0 := by
          change Ideal.Quotient.mk (Ideal.span {(X : K[X]) ^ p}) (X ^ (p - 1) * (X * g)) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hp_split']
          exact ⟨g, by ring⟩
        rwa [hw] at this
  · intro K G M N _ _ _ _ _ _ ρM ρN f
    constructor
    · intro h g
      rw [LinearMap.mem_ker]
      ext v
      exact sub_eq_zero.mpr (h g v)
    · intro h g v
      have hg := congr_arg (fun φ : M →ₗ[K] N => φ v) (LinearMap.mem_ker.mp (h g))
      exact sub_eq_zero.mp hg

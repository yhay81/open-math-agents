import OMAStatements.S_mo_96352
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_96352.main := by
  constructor
  · intro K G _ _ v π hπ r₁ r₂ hunit hpi
    ext x
    let k : ℤ := Multiplicative.toAdd (v x)
    have hvk : v (x * π ^ (-k)) = 1 := by
      rw [map_mul, map_zpow, hπ]
      change Multiplicative.ofAdd (Multiplicative.toAdd (v x)) *
        Multiplicative.ofAdd ((-k) • (1 : ℤ)) = 1
      rw [← ofAdd_add]
      have : k + (-k) • (1 : ℤ) = 0 := by simp
      change Multiplicative.ofAdd (k + (-k) • (1 : ℤ)) = 1
      rw [this]; rfl
    have hdecomp : x = (x * π ^ (-k)) * π ^ k := by group
    calc r₁ x
        = r₁ ((x * π ^ (-k)) * π ^ k) := by rw [← hdecomp]
      _ = r₁ (x * π ^ (-k)) * r₁ (π ^ k) := map_mul r₁ _ _
      _ = r₂ (x * π ^ (-k)) * r₂ (π ^ k) := by rw [hunit _ hvk, map_zpow, map_zpow, hpi]
      _ = r₂ ((x * π ^ (-k)) * π ^ k) := (map_mul r₂ _ _).symm
      _ = r₂ x := by rw [← hdecomp]
  · intro R _ π q hq
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · simp [zero_pow (by omega : q ≠ 0)]
    · rw [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
        Polynomial.derivative_X, Polynomial.derivative_X_pow]
      simp [zero_pow (by omega : q - 1 ≠ 0)]
    · rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        Polynomial.map_pow, Polynomial.map_X]
      have h0 : Ideal.Quotient.mk (Ideal.span {π}) π = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton π))
      simp [h0]

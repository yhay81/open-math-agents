import OMAStatements.S_mo_387422
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_387422.main := by
  intro H G _ _ φ Γ
  refine ⟨?_, ?_, fun h hh ↦ hh, ?_⟩
  · intro hinj htf x ⟨n, hn, hpow⟩
    have hgx : (⟨φ x.1, x.2⟩ : Γ) ^ n = 1 := by
      apply Subtype.ext
      change (φ x.1) ^ n = 1
      rw [← map_pow]
      have hx1 : (x.1 : H) ^ n = 1 := congrArg Subtype.val hpow
      rw [hx1, map_one]
    have h1 := htf ⟨φ x.1, x.2⟩ ⟨n, hn, hgx⟩
    have hfx : φ x.1 = φ 1 := by
      rw [map_one]
      exact congrArg Subtype.val h1
    exact Subtype.ext (hinj hfx)
  · intro h hh
    change φ h ∈ Γ
    rw [MonoidHom.mem_ker.mp hh]
    exact Γ.one_mem
  · intro _ htf x
    constructor
    · rintro ⟨n, hn, hpow⟩
      have hgx : (⟨φ x.1, x.2⟩ : Γ) ^ n = 1 := by
        apply Subtype.ext
        change (φ x.1) ^ n = 1
        rw [← map_pow]
        have hx1 : (x.1 : H) ^ n = 1 := congrArg Subtype.val hpow
        rw [hx1, map_one]
      have h1 := htf ⟨φ x.1, x.2⟩ ⟨n, hn, hgx⟩
      exact MonoidHom.mem_ker.mpr (congrArg Subtype.val h1)
    · intro hker
      rcases isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨x.1, hker⟩ : φ.ker)) with ⟨n, hn, hpow⟩
      exact ⟨n, hn, Subtype.ext (show x.1 ^ n = 1 from congrArg Subtype.val hpow)⟩

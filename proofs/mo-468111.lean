import OMAStatements.S_mo_468111
import Mathlib

open OMA.S_mo_468111

theorem OMA.solution : type_of% @OMA.S_mo_468111.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G X Y _ _ _
    refine ⟨⟨{
      toFun := fun ⟨⟨x, y⟩, h⟩ =>
        (⟨x, fun g => congrArg Prod.fst (h g)⟩, ⟨y, fun g => congrArg Prod.snd (h g)⟩)
      invFun := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ =>
        ⟨(x, y), fun g => Prod.ext (hx g) (hy g)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
    }⟩, ⟨{
      toFun := fun ⟨z, hz⟩ =>
        match z, hz with
        | Sum.inl x, hx => Sum.inl ⟨x, fun g => by
            have := hx g
            simpa using this⟩
        | Sum.inr y, hy => Sum.inr ⟨y, fun g => by
            have := hy g
            simpa using this⟩
      invFun := fun w =>
        match w with
        | Sum.inl ⟨x, hx⟩ => ⟨Sum.inl x, fun g => congrArg Sum.inl (hx g)⟩
        | Sum.inr ⟨y, hy⟩ => ⟨Sum.inr y, fun g => congrArg Sum.inr (hy g)⟩
      left_inv := fun ⟨z, _⟩ => by cases z <;> rfl
      right_inv := fun w => by cases w <;> rfl
    }⟩⟩
  · intro G _ H
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨g0, rfl⟩ := QuotientGroup.mk_surjective q
      rw [eq_top_iff]
      intro g _
      have hfix3 : (g0 * g * g0⁻¹) • (QuotientGroup.mk g0 : G ⧸ H) = QuotientGroup.mk g0 :=
        hq (g0 * g * g0⁻¹)
      have h3 : (QuotientGroup.mk (g0 * g) : G ⧸ H) = QuotientGroup.mk g0 := by
        have hmul : g0 * g * g0⁻¹ * g0 = g0 * g := by group
        simpa [hmul] using hfix3
      have hmem2 : g0⁻¹ * (g0 * g) ∈ H := QuotientGroup.eq.mp h3.symm
      simpa [mul_assoc] using hmem2
    · intro htop
      refine ⟨QuotientGroup.mk 1, fun g => ?_⟩
      change (QuotientGroup.mk (g * 1) : G ⧸ H) = QuotientGroup.mk 1
      apply QuotientGroup.eq.mpr
      rw [htop]
      trivial
  · intro G X Y _ _ _ f hfeq x hx g
    rw [← hfeq g x, hx g]
  · intro k _ n t w hdist v hv
    constructor
    · rintro ⟨c, hc⟩
      have hex : ∃ i0 : Fin (n + 1), v i0 ≠ 0 := by
        by_contra h
        push Not at h
        exact hv (funext h)
      obtain ⟨i0, hi0⟩ := hex
      refine ⟨i0, fun i hi => ?_⟩
      by_contra hvi
      have h0 : ((t ^ w i0 : kˣ) : k) * v i0 = (c : k) * v i0 := by
        simpa [Units.smul_def] using hc i0
      have h1 : ((t ^ w i : kˣ) : k) * v i = (c : k) * v i := by
        simpa [Units.smul_def] using hc i
      have heq0 : ((t ^ w i0 : kˣ) : k) = (c : k) := mul_right_cancel₀ hi0 h0
      have heq1 : ((t ^ w i : kˣ) : k) = (c : k) := mul_right_cancel₀ hvi h1
      have hteq : t ^ w i = t ^ w i0 := Units.ext (heq1.trans heq0.symm)
      exact hdist i i0 hi hteq
    · rintro ⟨i0, hi0⟩
      refine ⟨t ^ w i0, fun i => ?_⟩
      by_cases h : i = i0
      · subst h; rfl
      · simp [hi0 i h]

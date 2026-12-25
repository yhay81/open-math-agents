import OMAStatements.S_mo_31315
import Mathlib

open OMA.S_mo_31315

theorem OMA.solution : type_of% @OMA.S_mo_31315.main := by
  constructor
  · intro S hS
    by_cases hne : S.Nonempty
    · let X : Set ℝ := Prod.fst '' S
      let Y : Set ℝ := Prod.snd '' S
      have hXne : X.Nonempty := hne.image Prod.fst
      have hYne : Y.Nonempty := hne.image Prod.snd
      rcases hne with ⟨p0, hp0⟩
      have hXbdd : BddBelow X := by
        refine ⟨p0.1 - 1, ?_⟩
        rintro _ ⟨p, hp, rfl⟩
        have hd := hS p hp p0 hp0
        have hsq : (p.1 - p0.1) ^ 2 ≤ 1 := by
          unfold sqDist at hd; nlinarith [sq_nonneg (p.2 - p0.2)]
        nlinarith
      have hYbdd : BddBelow Y := by
        refine ⟨p0.2 - 1, ?_⟩
        rintro _ ⟨p, hp, rfl⟩
        have hd := hS p hp p0 hp0
        have hsq : (p.2 - p0.2) ^ 2 ≤ 1 := by
          unfold sqDist at hd; nlinarith [sq_nonneg (p.1 - p0.1)]
        nlinarith
      refine ⟨sInf X, sInf Y, fun p hp => ?_⟩
      refine ⟨csInf_le hXbdd ⟨p, hp, rfl⟩, ?_, csInf_le hYbdd ⟨p, hp, rfl⟩, ?_⟩
      · have hle : p.1 - 1 ≤ sInf X := by
          refine le_csInf hXne ?_
          rintro _ ⟨q, hq, rfl⟩
          have hd := hS p hp q hq
          have hsq : (p.1 - q.1) ^ 2 ≤ 1 := by
            unfold sqDist at hd; nlinarith [sq_nonneg (p.2 - q.2)]
          nlinarith
        linarith
      · have hle : p.2 - 1 ≤ sInf Y := by
          refine le_csInf hYne ?_
          rintro _ ⟨q, hq, rfl⟩
          have hd := hS p hp q hq
          have hsq : (p.2 - q.2) ^ 2 ≤ 1 := by
            unfold sqDist at hd; nlinarith [sq_nonneg (p.1 - q.1)]
          nlinarith
        linarith
    · exact ⟨0, 0, fun p hp => absurd ⟨p, hp⟩ hne⟩
  · intro a b x hx y hy
    rcases hx with ⟨hx1, hx2, hx3, hx4⟩
    rcases hy with ⟨hy1, hy2, hy3, hy4⟩
    unfold sqDist
    nlinarith [sq_nonneg (x.1 - y.1 - 1), sq_nonneg (x.1 - y.1 + 1),
      sq_nonneg (x.2 - y.2 - 1), sq_nonneg (x.2 - y.2 + 1)]

import OMAStatements.S_mo_498670
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Nilpotent.Basic

open OMA.S_mo_498670

theorem OMA.solution : type_of% @OMA.S_mo_498670.main := by
  intro k A _ _ _ eps hnil
  have hnt : Nontrivial A :=
    ⟨0, 1, fun h => zero_ne_one (α := k) (by simpa [map_zero, map_one] using congrArg eps h)⟩
  have hunit : ∀ a : A, IsUnit a ↔ eps a ≠ 0 := by
    intro a
    constructor
    · intro hu h0
      exact (hu.map eps.toRingHom).ne_zero h0
    · intro hne
      let u : A := algebraMap k A (eps a)
      let y : A := a - u
      have hu : IsUnit u := (isUnit_iff_ne_zero.2 hne).map (algebraMap k A)
      have hy : IsNilpotent y := hnil y (by simp [y, u])
      have hcomm : Commute y u := (Algebra.commutes (eps a) y).symm
      have ha : y + u = a := sub_add_cancel a u
      rw [← ha]
      exact hy.isUnit_add_right_of_commute hu hcomm
  refine ⟨IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_, hunit⟩
  by_cases h : eps a = 0
  · right
    rw [hunit]
    simp [h]
  · left
    exact (hunit a).2 h

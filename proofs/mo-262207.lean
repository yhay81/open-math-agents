import OMAStatements.S_mo_262207
import Mathlib

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_262207.main := by
  intro m n relAC relXB triad _ _ _ exc jmap bdry hex1 hex2 hconn A0 B0 _ _ w
  have hbij : ∀ q, q < m + n + 1 → Function.Bijective (exc q) := by
    intro q hq
    haveI : Subsingleton (triad q) := hconn q (by omega)
    haveI : Subsingleton (triad (q + 1)) := hconn (q + 1) (by omega)
    constructor
    · intro x y hxy
      have hsub : exc q (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      rcases (hex1 q (x - y)).mp hsub with ⟨t, ht⟩
      have ht0 : t = 0 := Subsingleton.elim t 0
      rw [ht0, map_zero] at ht
      exact sub_eq_zero.mp ht.symm
    · intro y
      have hy : jmap q y = 0 := Subsingleton.elim (jmap q y) 0
      exact (hex2 q y).mp hy
  have hsurj : Function.Surjective (exc (m + n + 1)) := by
    haveI : Subsingleton (triad (m + n + 1)) := hconn (m + n + 1) le_rfl
    intro y
    have hy : jmap (m + n + 1) y = 0 := Subsingleton.elim _ 0
    exact (hex2 (m + n + 1) y).mp hy
  have hker :
      LinearMap.ker (exc (m + n + 1)) =
        LinearMap.range ((bdry (m + n + 1)).comp w.toLinearMap) := by
    ext x
    constructor
    · intro hx
      have hzero : exc (m + n + 1) x = 0 := hx
      rcases (hex1 (m + n + 1) x).mp hzero with ⟨t, ht⟩
      refine ⟨w.symm t, ?_⟩
      change bdry (m + n + 1) (w (w.symm t)) = x
      rw [w.apply_symm_apply, ht]
    · rintro ⟨z, rfl⟩
      exact (hex1 (m + n + 1) _).mpr ⟨w z, rfl⟩
  have hquot :
      Nonempty ((relAC (m + n + 1) ⧸
          LinearMap.range ((bdry (m + n + 1)).comp w.toLinearMap)) ≃ₗ[ℤ]
        relXB (m + n + 1)) :=
    ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
      ((exc (m + n + 1)).quotKerEquivOfSurjective hsurj)⟩
  refine ⟨hbij, hsurj, hker, hquot, ?_⟩
  intro k hmk hnk
  constructor
  · intro q hq
    exact hbij q (by omega)
  · have heq : m + n + 1 = 2 * k + 2 := by omega
    rw [← heq]
    exact hsurj

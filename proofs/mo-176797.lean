import OMAStatements.S_mo_176797
import Mathlib

open OMA.S_mo_176797

theorem OMA.solution : type_of% @OMA.S_mo_176797.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Standard symplectic form alternating, skew, nondegenerate
    intro u v
    refine ⟨by unfold stdOmega; ring, by unfold stdOmega; ring, fun h => ?_⟩
    have h1 := h (0, 1)
    have h2 := h (1, 0)
    unfold stdOmega at h1 h2
    exact Prod.ext (show u.1 = 0 by linarith) (show u.2 = 0 by linarith)
  · -- (2) S^1 rotation preserves stdOmega and stdMu
    intro θ u v
    have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    constructor
    · unfold stdOmega rot
      linear_combination (u.1 * v.2 - u.2 * v.1) * hsc
    · unfold stdMu rot
      linear_combination ((u.1 ^ 2 + u.2 ^ 2) / 2) * hsc
  · -- (3) Moment map nonneg, zero locus, Hamilton equation
    intro p v
    refine ⟨by unfold stdMu; positivity, ?_, by unfold stdOmega infGen; ring⟩
    unfold stdMu
    constructor
    · intro h
      have h1 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have h2 : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      exact Prod.ext h1 h2
    · intro h; simp [h]
  · -- (4) Lerman symplectic-cut level sets and partition
    intro X μ c x z w
    have hmu0 : ∀ q : ℝ × ℝ, 0 ≤ stdMu q := fun q => by unfold stdMu; positivity
    have hmuz : ∀ q : ℝ × ℝ, stdMu q = 0 ↔ q = 0 := fun q => by
      unfold stdMu
      constructor
      · intro h
        exact Prod.ext (show q.1 = 0 by nlinarith [sq_nonneg q.1, sq_nonneg q.2])
          (show q.2 = 0 by nlinarith [sq_nonneg q.1, sq_nonneg q.2])
      · intro h; simp [h]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      have hz_nn := hmu0 z
      refine ⟨by linarith, ?_, ?_⟩
      · constructor
        · intro hz; rw [hz, (hmuz 0).mpr rfl] at h; linarith
        · intro heq; exact (hmuz z).mp (by linarith)
      · constructor
        · intro hz
          have hpos : 0 < stdMu z := lt_of_le_of_ne hz_nn (fun h0 => hz ((hmuz z).mp h0.symm))
          linarith
        · intro hlt hz; rw [hz, (hmuz 0).mpr rfl] at h; linarith
    · intro hle
      unfold stdMu
      have hnn : 0 ≤ 2 * (μ x - c) := by linarith
      rw [Real.sq_sqrt hnn]
      ring
    · intro h
      have hw_nn := hmu0 w
      refine ⟨by linarith, ?_, ?_⟩
      · constructor
        · intro hw; rw [hw, (hmuz 0).mpr rfl] at h; linarith
        · intro heq; exact (hmuz w).mp (by linarith)
      · constructor
        · intro hw
          have hpos : 0 < stdMu w := lt_of_le_of_ne hw_nn (fun h0 => hw ((hmuz w).mp h0.symm))
          linarith
        · intro hlt hw; rw [hw, (hmuz 0).mpr rfl] at h; linarith
    · exact lt_trichotomy (μ x) c

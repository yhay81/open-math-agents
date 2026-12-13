import OMAStatements.S_mo_447487
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

theorem OMA.solution : type_of% @OMA.S_mo_447487.main := by
  intro V _ _ G _ d hreg
  constructor
  · funext v
    simpa [Pi.smul_apply, smul_eq_mul] using
      G.adjMatrix_mulVec_const_apply_of_regular (α := ℝ) (a := 1) hreg (v := v)
  · intro μ x hx hmul
    have hex : ∃ v : V, x v ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    rcases hex with ⟨v₁, hv₁⟩
    have hne : (Finset.univ : Finset V).Nonempty := ⟨v₁, Finset.mem_univ v₁⟩
    rcases Finset.exists_max_image Finset.univ (fun v => |x v|) hne with ⟨v₀, _, hv₀⟩
    have hpos : 0 < |x v₀| := lt_of_lt_of_le (abs_pos.mpr hv₁) (hv₀ v₁ (Finset.mem_univ v₁))
    have heq : (G.adjMatrix ℝ).mulVec x v₀ = μ * x v₀ := by
      have := congrFun hmul v₀
      simpa [Pi.smul_apply, smul_eq_mul] using this
    have hsum : (G.adjMatrix ℝ).mulVec x v₀ = ∑ w ∈ G.neighborFinset v₀, x w :=
      G.adjMatrix_mulVec_apply v₀ x
    have hle : |μ| * |x v₀| ≤ (d : ℝ) * |x v₀| := by
      calc
        |μ| * |x v₀| = |μ * x v₀| := (abs_mul μ (x v₀)).symm
        _ = |∑ w ∈ G.neighborFinset v₀, x w| := by rw [← heq, hsum]
        _ ≤ ∑ w ∈ G.neighborFinset v₀, |x w| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _w ∈ G.neighborFinset v₀, |x v₀| :=
          Finset.sum_le_sum (fun w _ => hv₀ w (Finset.mem_univ w))
        _ = ((G.neighborFinset v₀).card : ℝ) * |x v₀| := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ = (d : ℝ) * |x v₀| := by
          rw [G.card_neighborFinset_eq_degree, hreg v₀]
    exact le_of_mul_le_mul_right hle hpos

import OMAStatements.S_mo_370616
import Mathlib.Tactic.LinearCombination

theorem OMA.solution : type_of% @OMA.S_mo_370616.main := by
  intro k L _ _ _
  refine ⟨fun f hf x y => by rw [hf, neg_zero], ?_⟩
  intro ω halt hcoc x y z
  have skew : ∀ a b : L, ω a b = -ω b a := by
    intro a b
    have h := halt (a + b)
    simp only [map_add, LinearMap.add_apply, halt] at h
    linear_combination h
  have h1 : ω y ⁅x, z⁆ = ω ⁅z, x⁆ y := by
    rw [skew, ← lie_skew z x, map_neg, LinearMap.neg_apply]
  have h2 : ω ⁅y, z⁆ x = -ω x ⁅y, z⁆ := skew _ _
  have h3 := hcoc x y z
  rw [h1]
  linear_combination -h3 + h2

import OMAStatements.S_mo_390574
import Mathlib

open OMA.S_mo_390574
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_390574.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨⟨fun e1 e2 => ?_⟩, ⟨fun e1 e2 => ?_⟩⟩
    · ext x
      fin_cases x
      · exact (map_zero e1).trans (map_zero e2).symm
      · exact (map_one e1).trans (map_one e2).symm
    · ext x
      have h1 : ∀ e : ZMod 2 ≃+ ZMod 2, e 1 = 1 := fun e => by
        have hne : e 1 ≠ 0 := fun h0 => by
          have := e.injective (h0.trans (map_zero e).symm)
          exact one_ne_zero this
        have hcases : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
        exact (hcases (e 1)).resolve_left hne
      fin_cases x
      · exact (map_zero e1).trans (map_zero e2).symm
      · change e1 1 = e2 1; rw [h1 e1, h1 e2]
  · intro k _ A B _ _ _ _ _ _ n
    rw [Module.finrank_pi_fintype]
    calc ∑ i : Fin (n + 1), Module.finrank k (A i.1 ⊗[k] B (n - i.1))
        = ∑ i : Fin (n + 1), Module.finrank k (A i.1) * Module.finrank k (B (n - i.1)) := by
          apply Finset.sum_congr rfl; intro i _
          exact Module.finrank_tensorProduct
      _ = ∑ i ∈ Finset.range (n + 1), Module.finrank k (A i) * Module.finrank k (B (n - i)) := by
          exact Fin.sum_univ_eq_sum_range (fun i => Module.finrank k (A i) * Module.finrank k (B (n - i))) (n + 1)
  · intro k _ A B C _ _ _ _ _ _ _ _ _ f g hf hg hexact
    have hrn := LinearMap.finrank_range_add_finrank_ker g
    have hrg : LinearMap.range g = ⊤ := LinearMap.range_eq_top.mpr hg
    rw [hrg, finrank_top, ← hexact] at hrn
    have hrf : Module.finrank k (LinearMap.range f) = Module.finrank k A :=
      (LinearEquiv.ofInjective f hf).finrank_eq.symm
    rw [hrf] at hrn
    linarith
  · intro k _ A A' B B' _ _ _ _ _ _ _ _ e1 e2
    exact ⟨TensorProduct.congr e1 e2⟩

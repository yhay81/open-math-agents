import OMAStatements.S_mo_184454
import Mathlib

open OMA.S_mo_184454

theorem OMA.solution : type_of% @OMA.S_mo_184454.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k V _ _ _
    constructor
    · rintro ⟨n, e, ε, hsnake⟩
      have hspan : Submodule.span k (Set.range e) = ⊤ := by
        rw [eq_top_iff]
        intro v _
        rw [← hsnake v]
        refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨i, rfl⟩
      exact Module.Finite.of_fg_top (by
        rw [← hspan]; exact Submodule.fg_span (Set.finite_range e))
    · intro hfin
      let b := Module.finBasis k V
      refine ⟨Module.finrank k V, b, fun i => b.coord i, fun v => ?_⟩
      exact b.sum_repr v
  · intro k V _ _ _ _ n e ε hsnake hbio
    have hli : LinearIndependent k e := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have h := congrArg (ε j) hc
      simp only [map_sum, map_smul, smul_eq_mul, map_zero, hbio] at h
      simpa using h
    have hspan : ⊤ ≤ Submodule.span k (Set.range e) := by
      intro v _
      rw [← hsnake v]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    let b : Module.Basis (Fin n) k V := Module.Basis.mk hli hspan
    have hcard : Module.finrank k V = n := by
      rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    simp [hbio, hcard]
  · intro k V _ _ _ _ n e ε hsnake f
    let b := Module.finBasis k V
    rw [LinearMap.trace_eq_matrix_trace k b f, Matrix.trace]
    have hfe : ∀ i : Fin n, f (e i) = ∑ j : Fin (Module.finrank k V), b.repr (f (e i)) j • b j :=
      fun i => (b.sum_repr (f (e i))).symm
    have hfb : ∀ j : Fin (Module.finrank k V), b j = ∑ i : Fin n, ε i (b j) • e i :=
      fun j => (hsnake (b j)).symm
    calc ∑ i : Fin n, ε i (f (e i))
        = ∑ i : Fin n, ε i (∑ j : Fin (Module.finrank k V), b.repr (f (e i)) j • b j) := by
          apply Finset.sum_congr rfl; intro i _; exact congrArg (ε i) (hfe i)
      _ = ∑ i : Fin n, ∑ j : Fin (Module.finrank k V), b.repr (f (e i)) j * ε i (b j) := by
          apply Finset.sum_congr rfl; intro i _
          simp only [map_sum, map_smul, smul_eq_mul]
      _ = ∑ j : Fin (Module.finrank k V), ∑ i : Fin n, ε i (b j) * b.repr (f (e i)) j := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro i _; ring
      _ = ∑ j : Fin (Module.finrank k V), b.repr (f (∑ i : Fin n, ε i (b j) • e i)) j := by
          apply Finset.sum_congr rfl; intro j _
          simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
      _ = ∑ j : Fin (Module.finrank k V), b.repr (f (b j)) j := by
          apply Finset.sum_congr rfl; intro j _; rw [← hfb j]
      _ = ∑ j : Fin (Module.finrank k V), LinearMap.toMatrix b b f j j := by
          apply Finset.sum_congr rfl; intro j _
          exact (LinearMap.toMatrix_apply b b f j j).symm
  · intro M R _ _ Z h0 hadd ι S a
    classical
    induction S using Finset.induction_on with
    | empty => simp [h0]
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.prod_insert hx, hadd, ih]

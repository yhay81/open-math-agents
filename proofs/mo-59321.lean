import OMAStatements.S_mo_59321
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped BigOperators
open OMA.S_mo_59321

namespace OMA.P_mo_59321

private lemma two_mul_row_content (r i : ℕ) :
    2 * ∑ j ∈ Finset.range r, ((j : ℤ) - (i : ℤ)) =
      (r : ℤ) * ((r : ℤ) - 2 * (i : ℤ) - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma cells_eq_biUnion (ν : YoungDiagram) :
    ν.cells = (Finset.range (ν.colLen 0)).biUnion (fun i =>
      (Finset.range (ν.rowLen i)).map ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩) := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map]
  constructor
  · intro hij
    have hj : j < ν.rowLen i := ν.mem_iff_lt_rowLen.1 hij
    have hi0 : (i, 0) ∈ ν := ν.mem_iff_lt_rowLen.2 (Nat.zero_lt_of_lt hj)
    have hi : i < ν.colLen 0 := ν.mem_iff_lt_colLen.1 hi0
    exact ⟨i, hi, j, hj, rfl⟩
  · rintro ⟨i', _, j', hj', h⟩
    cases h
    exact ν.mem_iff_lt_rowLen.2 hj'

private lemma cutAndJoinEigenvalue_eq_contents (ν : YoungDiagram) :
    cutAndJoinEigenvalue ν = 2 * ∑ b ∈ ν.cells, ((b.2 : ℤ) - (b.1 : ℤ)) := by
  rw [cells_eq_biUnion, Finset.sum_biUnion]
  · rw [Finset.mul_sum]
    unfold cutAndJoinEigenvalue
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_map]
    exact (two_mul_row_content (ν.rowLen i) i).symm
  · intro i _ i' _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [Finset.mem_map] at hp hp'
    rcases hp with ⟨_, _, rfl⟩
    rcases hp' with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

end OMA.P_mo_59321

theorem OMA.solution : type_of% @OMA.S_mo_59321.main := by
  intro ν
  have h1 := OMA.P_mo_59321.cutAndJoinEigenvalue_eq_contents ν
  refine ⟨h1, ?_⟩
  rw [OMA.P_mo_59321.cutAndJoinEigenvalue_eq_contents ν.transpose, h1, ← mul_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
  · intro b hb
    simp only [YoungDiagram.mem_cells] at hb ⊢
    exact (YoungDiagram.mem_transpose.1 hb)
  · intro a _ b _ h
    exact Prod.swap_injective h
  · intro b hb
    refine ⟨b.swap, ?_, Prod.swap_swap b⟩
    simp only [Finset.mem_coe, YoungDiagram.mem_cells] at hb ⊢
    exact YoungDiagram.mem_transpose.2 (by simpa using hb)
  · intro b _
    simp only [Prod.fst_swap, Prod.snd_swap]
    ring

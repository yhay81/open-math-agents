import OMAStatements.S_mo_169066
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

open OMA.S_mo_169066

private lemma finset_not_mem_ultrafilter {U : Ultrafilter ℕ} (hU : ∀ n : ℕ, ({n} : Set ℕ) ∉ U)
    (s : Finset ℕ) : (s : Set ℕ) ∉ U := by
  induction s using Finset.cons_induction with
  | empty =>
    simp
  | cons a s ha ih =>
    rw [Finset.coe_cons, Set.insert_eq]
    intro hmem
    rcases U.union_mem_iff.1 hmem with h1 | h2
    · exact hU a h1
    · exact ih h2

theorem OMA.solution : type_of% @OMA.S_mo_169066.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    exact ⟨Finset.Subset.refl _, Set.Subset.refl _, fun _ _ h => False.elim (h ‹_›)⟩
  · intro p q r ⟨hqp1, hpq2, hpq3⟩ ⟨hrq1, hqr2, hqr3⟩
    refine ⟨hrq1.trans hqp1, hpq2.trans hqr2, fun x hxp hxr => ?_⟩
    by_cases hxq : x ∈ q.1.1
    · exact hqr3 x hxq hxr
    · exact hqr2 (hpq3 x hxp hxq)
  · intro p q ⟨hqp1, hpq2, _⟩ ⟨hpq1, hqp2, _⟩
    apply Subtype.ext
    apply Prod.ext
    · exact Finset.Subset.antisymm hpq1 hqp1
    · exact Set.Subset.antisymm hpq2 hqp2
  · intro U hU p q hstem hpU hqU
    have hinterU : p.1.2 ∩ q.1.2 ∈ U := Filter.inter_mem hpU hqU
    have hinf : (p.1.2 ∩ q.1.2).Infinite := by
      intro hfin
      have hmem : (hfin.toFinset : Set ℕ) ∈ U := by
        simpa [Set.Finite.coe_toFinset] using hinterU
      exact finset_not_mem_ultrafilter hU hfin.toFinset hmem
    let r : MathiasCond :=
      ⟨(p.1.1, p.1.2 ∩ q.1.2), hinf, fun x hx y hy => p.2.2 x hx y hy.1⟩
    refine ⟨r, hinterU, ?_, ?_⟩
    · exact ⟨Finset.Subset.refl _, Set.inter_subset_left, fun _ hx hnx => False.elim (hnx hx)⟩
    · refine ⟨by rw [hstem], Set.inter_subset_right, fun x hx hnx => ?_⟩
      rw [← hstem] at hnx
      exact False.elim (hnx hx)

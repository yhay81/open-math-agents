import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos142TripleBalance

/-- Sum of the induced edge counts for all a-subsets of a q-uniform hypergraph. -/
theorem sum_induced_counts {α : Type*} [DecidableEq α]
    (X : Finset α) (edges : Finset (Finset α)) (q a : ℕ) (ha : q ≤ a)
    (hedges : ∀ e ∈ edges, e ⊆ X ∧ e.card = q) :
    ∑ S ∈ X.powersetCard a, (edges.filter (· ⊆ S)).card =
      edges.card * (X.card - q).choose (a - q) := by
  classical
  calc
    _ = ∑ S ∈ X.powersetCard a, ∑ e ∈ edges, if e ⊆ S then 1 else 0 := by simp
    _ = ∑ e ∈ edges, ∑ S ∈ X.powersetCard a, if e ⊆ S then 1 else 0 := Finset.sum_comm
    _ = ∑ e ∈ edges, (X.card - q).choose (a - q) := by
      apply Finset.sum_congr rfl
      intro e he
      obtain ⟨hs, hc⟩ := hedges e he
      simpa [hc] using Finset.card_filter_powersetCard_subset e X a hs (hc.trans_le ha)
    _ = _ := by simp

/-- The exact fixed-size sampling mean, including the finite population correction. -/
theorem mean_induced_counts {α : Type*} [DecidableEq α]
    (X : Finset α) (edges : Finset (Finset α)) (q a : ℕ) (ha : q ≤ a) (haX : a ≤ X.card)
    (hedges : ∀ e ∈ edges, e ⊆ X ∧ e.card = q) :
    (∑ S ∈ X.powersetCard a, ((edges.filter (· ⊆ S)).card : ℝ)) /
       (X.card.choose a : ℝ) =
      edges.card * (a.choose q : ℝ) / (X.card.choose q : ℝ) := by
  classical
  have ht : ∑ S ∈ X.powersetCard a, ((edges.filter (· ⊆ S)).card : ℝ) =
      (edges.card : ℝ) * ((X.card - q).choose (a - q) : ℝ) := by
    exact_mod_cast sum_induced_counts X edges q a ha hedges
  have hc : (X.card.choose a : ℝ) * (a.choose q : ℝ) =
      (X.card.choose q : ℝ) * ((X.card - q).choose (a - q) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := X.card) ha
  have h1 : (0 : ℝ) < X.card.choose a := by exact_mod_cast Nat.choose_pos haX
  have h2 : (0 : ℝ) < X.card.choose q := by exact_mod_cast Nat.choose_pos (ha.trans haX)
  rw [ht, div_eq_div_iff h1.ne' h2.ne']
  calc
    _ = (edges.card : ℝ) * ((X.card.choose q : ℝ) * ((X.card - q).choose (a - q) : ℝ)) := by ring
    _ = _ := by rw [← hc]; ring

end Erdos142TripleBalance

#print axioms Erdos142TripleBalance.sum_induced_counts
#print axioms Erdos142TripleBalance.mean_induced_counts

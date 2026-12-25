import OMAStatements.S_mo_436696
import Mathlib

open OMA.S_mo_436696

theorem OMA.solution : type_of% @OMA.S_mo_436696.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c
    refine ⟨min_comm a b, min_assoc a b c, min_self a, min_top_right a, add_zero a,
      WithTop.add_top a, ?_⟩
    cases a with
    | top => simp
    | coe r =>
      cases b with
      | top => simp
      | coe s =>
        cases c with
        | top => simp
        | coe t =>
          simp only [← WithTop.coe_min, ← WithTop.coe_add]
          exact congrArg WithTop.some (add_min r s t)
  · intro R _ v hv0 hvneg hultra
    have hstrict : ∀ x y : R, v x < v y → v (x + y) = v x := fun x y hlt => by
      apply le_antisymm
      · by_contra hgt
        push Not at hgt
        have hx : v x = v ((x + y) + (-y)) := by simp
        have hmin : min (v (x + y)) (v (-y)) ≤ v ((x + y) + (-y)) := hultra (x + y) (-y)
        rw [hvneg, ← hx] at hmin
        have hlt_min : v x < min (v (x + y)) (v y) := lt_min hgt hlt
        exact not_lt_of_ge hmin hlt_min
      · exact le_trans (le_of_eq (min_eq_left hlt.le).symm) (hultra x y)
    refine ⟨hstrict, fun ι s x _ hsum i₀ hi₀ hmin _ => ?_⟩
    classical
    by_contra hno
    push Not at hno
    have hsplit : x i₀ + ∑ j ∈ s.erase i₀, x j = 0 := by
      rw [Finset.add_sum_erase s x hi₀]; exact hsum
    have hsum_gt : ∀ t : Finset ι, (∀ j ∈ t, v (x i₀) < v (x j)) →
        v (x i₀) < v (∑ j ∈ t, x j) := by
      intro t ht
      induction t using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, hv0]
        exact lt_top_iff_ne_top.mpr ‹v (x i₀) ≠ ⊤›
      | @insert a t' ha ih =>
        rw [Finset.sum_insert ha]
        have ha' : v (x i₀) < v (x a) := ht a (Finset.mem_insert_self a t')
        have ht' : v (x i₀) < v (∑ j ∈ t', x j) :=
          ih (fun j hj => ht j (Finset.mem_insert_of_mem hj))
        exact lt_of_lt_of_le (lt_min ha' ht') (hultra _ _)
    have hrest_gt : v (x i₀) < v (∑ j ∈ s.erase i₀, x j) := by
      apply hsum_gt
      intro j hj
      have hmem : j ∈ s := Finset.mem_of_mem_erase hj
      have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
      exact lt_of_le_of_ne (hmin j hmem) (hno j hmem hne).symm
    have hxeq : v (x i₀ + ∑ j ∈ s.erase i₀, x j) = v (x i₀) := hstrict _ _ hrest_gt
    rw [hsplit, hv0] at hxeq
    exact ‹v (x i₀) ≠ ⊤› hxeq.symm
  · intro a b c d
    exact ⟨by ring, fun d₁ d₂ h1 h2 => Nat.mul_pos h1 h2⟩

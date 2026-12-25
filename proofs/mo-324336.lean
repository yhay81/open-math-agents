import OMAStatements.S_mo_324336
import Mathlib

namespace OMA.P_mo_324336

open OMA.S_mo_324336

end OMA.P_mo_324336

open OMA.P_mo_324336 OMA.S_mo_324336 in
theorem OMA.solution : type_of% @OMA.S_mo_324336.main := by
  intro u v u₁ v₁ u₂ v₂ x y z k m deg numEdges
  refine ⟨⟨by simp [whitney]; ring, by simp [whitney]; positivity⟩, ?_, ?_,
    ⟨by simp [whitneyJacMinors], by simp [whitneyJacMinors], by simp [whitneyJacMinors]; ring⟩,
    ⟨fun ⟨hx, hy, hz⟩ => ⟨⟨hx, hy⟩, ⟨hy, hz⟩, ⟨hx, hz⟩⟩,
     fun ⟨⟨hx, hy⟩, ⟨_, hz⟩, _⟩ => ⟨hx, hy, hz⟩⟩,
    fun hk => by unfold alexDual; omega,
    ⟨by decide, by decide, by decide⟩,
    ?_⟩
  · constructor
    · rintro ⟨hne, heq⟩
      simp only [whitney, Prod.mk.injEq] at heq
      rcases heq with ⟨hu, huv, hv2⟩
      subst hu
      have hv_eq : v₁ = v₂ ∨ v₂ = -v₁ := by
        have : (v₁ - v₂) * (v₁ + v₂) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
      rcases hv_eq with rfl | rfl
      · exact absurd rfl hne
      · have hvne : v₁ ≠ 0 := fun h0 => hne (by simp [h0])
        have hu0 : u₁ = 0 := by
          have : 2 * u₁ * v₁ = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h
          · linarith
          · exact absurd h hvne
        exact ⟨hu0, hu0, rfl, hvne⟩
    · rintro ⟨rfl, rfl, rfl, hvne⟩
      refine ⟨?_, by simp [whitney]⟩
      intro heq
      simp only [Prod.mk.injEq] at heq
      exact hvne (by linarith)
  · simp only [whitneyJacMinors, Prod.mk.injEq]
    constructor
    · rintro ⟨hu, hv, _⟩; exact ⟨hu, by linarith⟩
    · rintro ⟨rfl, rfl⟩; norm_num
  · intro hsum
    have hsplit : ∑ i : Fin m, deg i =
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => Odd (deg i)), deg i) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ Odd (deg i)), deg i) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => Odd (deg i)) deg).symm
    have hev_sum : Even (∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ Odd (deg i)), deg i) := by
      refine Finset.sum_induction deg Even (fun _ _ => Even.add) Even.zero ?_
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Nat.not_odd_iff_even.mp hi
    have hodd_sum : Even (∑ i ∈ Finset.univ.filter (fun i : Fin m => Odd (deg i)), deg i) := by
      have htot : Even (∑ i : Fin m, deg i) := by rw [hsum]; exact even_two_mul numEdges
      rw [hsplit] at htot
      exact (Nat.even_add.mp htot).mpr hev_sum
    have hmod : (∑ i ∈ Finset.univ.filter (fun i : Fin m => Odd (deg i)), deg i) % 2 =
        (Finset.univ.filter (fun i : Fin m => Odd (deg i))).card % 2 := by
      have hcong : ∀ s : Finset (Fin m), (∀ i ∈ s, deg i % 2 = 1) →
          (∑ i ∈ s, deg i) % 2 = s.card % 2 := fun s hs => by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
          have ha1 := hs a (Finset.mem_insert_self a s)
          have ih' := ih fun i hi => hs i (Finset.mem_insert_of_mem hi)
          omega
      exact hcong _ fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Nat.odd_iff.mp hi
    rw [Nat.even_iff] at hodd_sum ⊢
    omega

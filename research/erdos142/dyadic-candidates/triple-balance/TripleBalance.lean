import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Erdos142TripleBalance

/-- Values of a statistic on fixed-size subsets approximate every level between
two observed values to within half its maximum increase in one exchange. -/
theorem exchange_intermediate {α : Type*} [DecidableEq α]
    (X low high : Finset α) (a : ℕ) (F : Finset α → ℝ) (level step : ℝ)
    (hstep : 0 ≤ step)
    (hLow : low ⊆ X) (hHigh : high ⊆ X)
    (cLow : low.card = a) (cHigh : high.card = a)
    (fLow : F low ≤ level) (fHigh : level ≤ F high)
    (increase : ∀ S ⊆ X, S.card = a → ∀ x ∈ S, ∀ y ∈ X, y ∉ S →
      F (insert y (S.erase x)) - F S ≤ step) :
    ∃ A ⊆ X, A.card = a ∧ |F A - level| ≤ step / 2 := by
  classical
  let P := ∃ A ⊆ X, A.card = a ∧ |F A - level| ≤ step / 2
  suffices walk : ∀ n (S : Finset α), (S \ high).card = n →
      S ⊆ X → S.card = a → F S ≤ level → P by
    exact walk _ low rfl hLow cLow fLow
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hn hS cS fS
    by_cases heq : S = high
    · have h : F S = level := le_antisymm fS (heq ▸ fHigh)
      exact ⟨S, hS, cS, by simp [h]; linarith⟩
    obtain ⟨x, hx, hxh⟩ := Finset.not_subset.mp
      (fun h => heq (Finset.eq_of_subset_of_card_le h (by omega)))
    obtain ⟨y, hy, hys⟩ := Finset.not_subset.mp
      (fun h => heq (Finset.eq_of_subset_of_card_le h (by omega)).symm)
    let V := insert y (S.erase x)
    have hV : V ⊆ X := Finset.insert_subset (hHigh hy) ((Finset.erase_subset _ _).trans hS)
    have cV : V.card = a := by
      have hy' : y ∉ S.erase x := fun h => hys (Finset.mem_of_mem_erase h)
      have hp := Finset.card_pos.mpr ⟨x, hx⟩
      rw [Finset.card_insert_of_notMem hy', Finset.card_erase_of_mem hx]
      omega
    have finc := increase S hS cS x hx y (hHigh hy) hys
    change F V - F S ≤ step at finc
    by_cases below : F V ≤ level
    · have hdiff : V \ high = (S \ high).erase x := by
        ext z
        simp only [V, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        grind
      have hs : (V \ high).card < n := by
        rw [hdiff, ← hn]
        exact Finset.card_lt_card (Finset.erase_ssubset (Finset.mem_sdiff.mpr ⟨hx, hxh⟩))
      exact ih _ hs V rfl hV cV below
    · by_cases hnear : level - F S ≤ step / 2
      · exact ⟨S, hS, cS, by rw [abs_of_nonpos (sub_nonpos.mpr fS)]; linarith⟩
      · exact ⟨V, hV, cV, by rw [abs_of_nonneg (by linarith : 0 ≤ F V - level)]; linarith⟩

end Erdos142TripleBalance

#print axioms Erdos142TripleBalance.exchange_intermediate

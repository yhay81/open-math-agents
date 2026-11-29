import TripleBalance
import Mathlib.Tactic.Ring

namespace Erdos142TripleBalance

/-- At fixed size, an integer increment between zero and the exchange bound
moves the statistic to any integer between the given endpoint values. -/
theorem exchange_integer_fill {α : Type*} [DecidableEq α]
    (X low high : Finset α) (a : ℕ) (F : Finset α → ℕ) (target width : ℕ)
    (hLow : low ⊆ X) (hHigh : high ⊆ X)
    (cLow : low.card = a) (cHigh : high.card = a)
    (fLow : F low ≤ target) (fHigh : target ≤ F high)
    (increase : ∀ S ⊆ X, S.card = a → ∀ x ∈ S, ∀ y ∈ X, y ∉ S →
      F (insert y (S.erase x)) ≤ F S + width) :
    ∃ A ⊆ X, A.card = a ∧ ∃ z ≤ width, F A + z = target := by
  classical
  by_cases hnear : target ≤ F low + width
  · exact ⟨low, hLow, cLow, target - F low, by omega, by omega⟩
  have hwidth : (0 : ℝ) ≤ width := Nat.cast_nonneg _
  have hLow' : (F low : ℝ) ≤ (target : ℝ) - width / 2 := by
    have hh : (F low : ℝ) + width < target := by exact_mod_cast (lt_of_not_ge hnear)
    linarith
  have hHigh' : (target : ℝ) - width / 2 ≤ F high := by
    have hh : (target : ℝ) ≤ F high := by exact_mod_cast fHigh
    linarith
  obtain ⟨A, hA, cA, hval⟩ :=
    exchange_intermediate X low high a (fun S => (F S : ℝ)) _ (width : ℝ)
      hwidth hLow hHigh cLow cHigh hLow' hHigh' (by
        intro S hs cs x hx y hy hys
        have hh : (F (insert y (S.erase x)) : ℝ) ≤ F S + (width : ℝ) := by
          exact_mod_cast increase S hs cs x hx y hy hys
        linarith)
  obtain ⟨hl, hr⟩ := abs_le.mp hval
  have hbelow : (F A : ℝ) ≤ target := by linarith
  have habove : (target : ℝ) ≤ F A + (width : ℝ) := by linarith
  have hbelow' : F A ≤ target := by exact_mod_cast hbelow
  have habove' : target ≤ F A + width := by exact_mod_cast habove
  exact ⟨A, hA, cA, target - F A, by omega, by omega⟩

/-- Independent choices worth W or one fill the entire integer interval. -/
theorem two_digit_fill (W h t : ℕ) (hW : 0 < W) (ht : t < (h + 1) * W) :
    ∃ i ≤ h, ∃ j < W, i * W + j = t := by
  refine ⟨t / W, ?_, t % W, Nat.mod_lt _ hW, ?_⟩
  · have hdiv := (Nat.div_lt_iff_lt_mul hW).mpr ht
    omega
  · simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div t W

end Erdos142TripleBalance

#print axioms Erdos142TripleBalance.exchange_integer_fill
#print axioms Erdos142TripleBalance.two_digit_fill

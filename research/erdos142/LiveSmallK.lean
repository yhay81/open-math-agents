import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3
import Mathlib

/-! Exact cases of the pinned Erdős 142 extremal function at lengths zero, one, and two.
The pinned FormalConjectures AP/Basic module proves the zero and one cases.
The upper bound for length two, the pair characterization, and the cardinality bound
are from the accepted reduction R3 by @mucoucah. -/

namespace Erdos142SmallK

open Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R3 Asymptotics Filter

theorem zero_length (N : ℕ) : r 0 N = N :=
  Set.IsAPOfLengthFree.maxCard_zero N

theorem one_length (N : ℕ) : r 1 N = N :=
  Set.IsAPOfLengthFree.maxCard_one N

theorem two_length (N : ℕ) : r 2 N = min N 1 := by
  cases N with
  | zero =>
    simpa using r_mul_le (k := 2) (by decide) 0 0
  | succ n =>
    have hN : 1 ≤ n+1 := by omega
    have hint : ({1} : Finset ℕ) ⊆ Finset.Icc 1 (n+1) := by
      simpa using hN
    have hfree : (({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree (2 : ℕ) := by
      apply (apFree_iff (k := 2) (by decide)).2
      rintro ⟨a, d, hd, hall⟩
      have h₀ := hall 0 (by decide)
      have h₁ := hall 1 (by decide)
      simp at h₀ h₁
      omega
    have lower : 1 ≤ r 2 (n+1) := by simpa using card_le_r hint hfree
    simpa only [Nat.min_eq_right hN] using le_antisymm (r_two_le_one _) lower

/-- For each k < 3, an elementary profile gives the exact eventual real-valued sequence. -/
theorem small_profile {k : ℕ} (hk : k < 3) :
    (fun N : ℕ => (r k N : ℝ)) =ᶠ[atTop]
      (fun N : ℕ => if k ≤ 1 then (N : ℝ) else 1) := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  interval_cases k <;> simp [zero_length, one_length, two_length, Nat.min_eq_right hN]

theorem small_profile_isTheta {k : ℕ} (hk : k < 3) :
    (fun N : ℕ => (r k N : ℝ)) =Θ[atTop]
      (fun N : ℕ => if k ≤ 1 then (N : ℝ) else 1) :=
  (small_profile hk).isTheta

end Erdos142SmallK

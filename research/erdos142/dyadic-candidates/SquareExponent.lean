import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3
import Mathlib

/-! Compare candidate densities using only the lengths two to a square exponent. -/

namespace Erdos142SquareExponent
open Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- Density at length two to the power j. -/
noncomputable def density (k j : ℕ) : ℝ := (r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j

/-- A longer dyadic interval breaks into translates of the shorter one. -/
theorem density_antitone {k : ℕ} (hk : 2 ≤ k) : Antitone (density k) := by
  apply antitone_nat_of_succ_le
  intro j
  have h := r_mul_le hk (2 ^ j) 2
  rw [show 2 * (2 : ℕ)^j = 2^(j+1) by rw [pow_succ, mul_comm]] at h
  have h' : (r k (2^(j+1)) : ℝ) ≤ 2 * (r k (2^j) : ℝ) := by exact_mod_cast h
  unfold density
  rw [show (2:ℝ) ^ (j+1) = (2:ℝ)^j * 2 from pow_succ _ _]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_right h' (show 0 ≤ (2:ℝ)^j by positivity)]

/-- A bounded ratio of successive grid values lets square exponents suffice. -/
theorem square_exponent_bounds {k : ℕ} (hk : 2 ≤ k) (f : ℕ → ℝ)
    {lower upper q : ℝ} (hl : 0 ≤ lower) {M : ℕ}
    (hq : ∀ m ≥ M, q * f m ≤ f (m+1))
    (hs : ∀ m ≥ M, lower * f m ≤ density k (m^2) ∧ density k (m^2) ≤ upper * f m)
    {j : ℕ} (hj : M ≤ j.sqrt) :
    (lower * q) * f j.sqrt ≤ density k j ∧ density k j ≤ upper * f j.sqrt := by
  have hnext := (hs (j.sqrt + 1) (by omega)).1
  have hdrop := (density_antitone hk) (Nat.lt_succ_sqrt' j).le
  have hprev := (density_antitone hk) (Nat.sqrt_le' j)
  constructor
  · calc
      (lower*q)*f j.sqrt = lower*(q*f j.sqrt) := mul_assoc _ _ _
      _ ≤ lower*f (j.sqrt+1) := mul_le_mul_of_nonneg_left (hq _ hj) hl
      _ ≤ density k ((j.sqrt+1)^2) := hnext
      _ ≤ density k j := hdrop
  · exact hprev.trans (hs j.sqrt hj).2

/-- Choose a decay ratio independently. Matching geometric bounds only at lengths
    2^(m²) give matching bounds at every dyadic length, losing one factor q. -/
theorem square_exponent_geometric {k M : ℕ} (hk : 2 ≤ k) {lower upper q : ℝ}
    (hl : 0 ≤ lower)
    (hs : ∀ m ≥ M, lower * q^m ≤ density k (m^2) ∧ density k (m^2) ≤ upper * q^m)
    {j : ℕ} (hj : M ≤ j.sqrt) :
    (lower*q)*q^j.sqrt ≤ density k j ∧ density k j ≤ upper*q^j.sqrt := by
  apply square_exponent_bounds hk (fun m => q^m) hl _ hs hj
  intro m _
  simp [pow_succ, mul_comm]

end Erdos142SquareExponent

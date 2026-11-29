import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

/-! Exact dyadic tail and rounding bounds for uniform families of independent sets. -/
namespace Erdos142RegularDyadicSplit
open Finset

def envelope (r : ℕ → ℕ) (j : ℕ) : ℕ := (∑ i∈range j, r (2^i)) + r 1
def gap (r : ℕ → ℕ) (i : ℕ) : ℕ := 2*r (2^i) - r (2^(i+1))

lemma envelope_succ (r : ℕ → ℕ) (j : ℕ) :
    envelope r (j+1) = r (2^j) + envelope r j := by
  simp only [envelope,sum_range_succ]
  omega

lemma doubling (r : ℕ → ℕ) (sub : ∀ a b, r (a+b) ≤ r a + r b) (j : ℕ) :
    r (2^(j+1)) ≤ 2*r (2^j) := by
  simpa only [pow_succ,Nat.mul_two,Nat.two_mul] using sub (2^j) (2^j)

/-- Two complement intervals with combined length 2^j cost at most the envelope. -/
theorem two_intervals (r : ℕ → ℕ) (h0 : r 0=0) (sub : ∀ a b, r (a+b) ≤ r a+r b)
    (j a : ℕ) (ha : a ≤ 2^j) : r a + r (2^j-a) ≤ envelope r j := by
  induction j generalizing a with
  | zero =>
    have h : a=0 ∨ a=1 := by simp only [pow_zero] at ha; omega
    rcases h with rfl|rfl <;> simp [h0,envelope]
  | succ j ih =>
    have poweq : 2^(j+1)=2^j+2^j := by rw [pow_succ,Nat.mul_two]
    have one (s:ℕ) (hs:s≤2^j) : r s + r (2^(j+1)-s) ≤ envelope r (j+1) := by
      have sep : 2^(j+1)-s = 2^j + (2^j-s) := by omega
      rw [sep,envelope_succ]
      have tr := sub (2^j) (2^j-s)
      have inner := ih s hs
      omega
    by_cases half : a≤2^j
    · exact one a half
    · have rfl' : 2^(j+1)-(2^(j+1)-a)=a := by omega
      simpa only [rfl',add_comm] using one (2^(j+1)-a) (by omega)

/-- The extra cost of arbitrary interval endpoints telescopes exactly as a sum of doubling gaps. -/
theorem envelope_eq (r : ℕ → ℕ) (sub : ∀ a b, r (a+b) ≤ r a+r b) (j : ℕ) :
    envelope r j = r (2^j) + ∑ i∈range j, gap r i := by
  induction j with
  | zero => simp [envelope]
  | succ j ih =>
    rw [envelope_succ,ih,sum_range_succ]
    have h := doubling r sub j
    dsimp [gap]
    omega

/-- The window law with N starting positions has b ≥ floor(s²/r). Its integral error has no
additive rounding term. -/
lemma squared_rounding (r s b : ℕ) (hs : s≤r) (hb : s^2/r≤b) : r-b≤2*(r-s) := by
  by_cases hr:r=0
  · omega
  by_contra! h
  have hm : s^2<(b+1)*r := (Nat.div_lt_iff_lt_mul (by omega)).mp (by omega)
  have twice : b+1+r≤2*s := by omega
  have prod := Nat.mul_le_mul_right r twice
  zify at hm prod
  nlinarith [sq_nonneg ((r:ℤ)-(s:ℤ))]

theorem transfer (r : ℕ → ℕ) (sub : ∀ a b, r (a+b) ≤ r a+r b) (j b : ℕ)
    (hb : (r (2^(j+1)) - envelope r j)^2 / r (2^j) ≤ b) :
    r (2^j)-b ≤ 2*(∑ i∈range (j+1), gap r i) := by
  have hd := doubling r sub j
  have he := envelope_eq r sub j
  have hr := squared_rounding _ _ _ (by omega : r (2^(j+1))-envelope r j ≤ r (2^j)) hb
  rw [sum_range_succ]
  simp only [gap]
  simp only [gap] at he
  omega

end Erdos142RegularDyadicSplit
#print axioms Erdos142RegularDyadicSplit.two_intervals
#print axioms Erdos142RegularDyadicSplit.envelope_eq
#print axioms Erdos142RegularDyadicSplit.transfer

import MersenneTail
import MersenneEdges

/-! An arithmetic saturation test for every length at least two and every finite interval. -/

namespace Erdos142Mersenne

open Erdos142

def saturationTest (k q u : ℕ) : Prop :=
  if q=0 then True
  else if q=1 then u < k-1 ∨ Odd k
  else if k ≤ q then False
  else if u < k-q then (q-1)*(k-largestGoodStep q k) ≤ k-1-u
  else GoodStep (q+1) k ∨ (u=k-q ∧ GoodStep q (k-1) ∧ q+1 ∣ k-1)

theorem saturation_coordinates {k q u : ℕ} (hk : 1 < k) (hu : u < k) :
    r k (q*k+u)=q*k+u-q ↔ saturationTest k q u := by
  by_cases h0 : q=0
  · subst q
    simpa [saturationTest] using saturation_zero_quotient hk hu
  by_cases h1 : q=1
  · subst q
    simpa [saturationTest] using saturation_one_quotient hk hu
  have hq : 2 ≤ q := by omega
  by_cases hbig : k ≤ q
  · simpa [saturationTest,h0,h1,hbig] using saturation_large_quotient (u := u) hk hbig
  have hqk : q < k := by omega
  by_cases hshort : u < k-q
  · simpa [saturationTest,h0,h1,hbig,hshort] using rectangular_saturation hq hqk hshort
  · simpa [saturationTest,h0,h1,hbig,hshort] using tail_saturation hq hqk hu (by omega)

theorem all_interval_saturation (k N : ℕ) (hk : 1 < k) :
    r k N=N-N/k ↔ saturationTest k (N/k) (N%k) := by
  have h := saturation_coordinates (q := N/k) hk (Nat.mod_lt N (by omega))
  rwa [Nat.div_add_mod' N k] at h

end Erdos142Mersenne
#print axioms Erdos142Mersenne.all_interval_saturation

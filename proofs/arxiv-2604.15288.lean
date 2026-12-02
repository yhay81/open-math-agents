import OMAStatements.S_arxiv_2604_15288
import Mathlib

-- Problem: the front-door functional on the canonical front-door graph (arXiv 2604.15288)
-- With q(x) = ∑_u P(u) P(x|u): P(x,z) = P(z|x) q(x) and P(x) = q(x). Hence
-- P(z|x*) = pZ(x*, z) and P(y|z,x) P(x) = ∑_u P(u) P(x|u) P(y|z,u); summing over x removes
-- P(x|u), which leaves the truncated factorization.

open OMA.S_arxiv_2604_15288 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_15288.main := by
  intro U X Z Y _ _ _ _ pU pX pZ pY hU0 hU1 hX0 hX1 hZ0 hZ1 hY0 hY1 hpos xs y
  set q : X → ℝ := fun x => ∑ u, pU u * pX u x with hq
  have hXZ : ∀ x z, obsXZ pU pX pZ pY x z = pZ x z * q x := by
    intro x z
    unfold obsXZ obs
    rw [Finset.sum_comm]
    have : ∀ u, ∑ y, pU u * pX u x * pZ x z * pY z u y = pU u * pX u x * pZ x z := by
      intro u; rw [← Finset.mul_sum, hY1, mul_one]
    rw [Finset.sum_congr rfl fun u _ => this u, hq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring
  have hX : ∀ x, obsX pU pX pZ pY x = q x := by
    intro x
    unfold obsX
    simp only [hXZ]
    rw [← Finset.sum_mul, hZ1, one_mul]
  have hXZpos : ∀ x z, 0 < obsXZ pU pX pZ pY x z := by
    intro x z
    unfold obsXZ
    exact Finset.sum_pos (fun y _ => hpos x z y) ⟨y, Finset.mem_univ _⟩
  have hZne : ∀ x z, pZ x z ≠ 0 := by
    intro x z h; have := hXZpos x z; rw [hXZ, h, zero_mul] at this; exact lt_irrefl _ this
  have hqne : ∀ x, q x ≠ 0 := by
    intro x h
    obtain ⟨z⟩ : Nonempty Z := by
      by_contra hz
      rw [not_nonempty_iff] at hz
      have := hZ1 x
      simp at this
    have := hXZpos x z; rw [hXZ, h, mul_zero] at this; exact lt_irrefl _ this
  have hobs : ∀ x z, obs pU pX pZ pY x z y = pZ x z * ∑ u, pU u * pX u x * pY z u y := by
    intro x z
    unfold obs
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by ring
  unfold frontDoor doEffect
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hXZ, hX, mul_div_cancel_right₀ _ (hqne xs)]
  have inner : ∀ x, obs pU pX pZ pY x z y / obsXZ pU pX pZ pY x z * obsX pU pX pZ pY x =
      ∑ u, pU u * pX u x * pY z u y := by
    intro x
    rw [hobs, hXZ, hX]
    field_simp [hZne x z, hqne x]
  simp only [inner]
  rw [Finset.sum_comm]
  have : ∀ u, ∑ x, pU u * pX u x * pY z u y = pU u * pY z u y := by
    intro u
    have e : ∀ x, pU u * pX u x * pY z u y = pU u * pY z u y * pX u x := fun x => by ring
    simp only [e]
    rw [← Finset.mul_sum, hX1, mul_one]
  simp only [this, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

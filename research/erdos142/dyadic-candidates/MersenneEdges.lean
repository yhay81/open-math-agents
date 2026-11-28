import MersenneSaturation

/-! Exact saturation for quotients zero, one and at least the progression length. -/

namespace Erdos142Mersenne

open Erdos142 Finset OMA.R_Erdos142_erdos_142_variants_lower_R3

theorem saturation_zero_quotient {k u : ℕ} (hk : 1 < k) (hu : u < k) :
    r k u = u := by
  have hf : ((Icc 1 u : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff hk).mpr
    rintro ⟨a,d,hd,hall⟩
    have ha : a ∈ Icc 1 u := by simpa using hall 0 (by omega)
    have hstart := (mem_Icc.mp ha).1
    have hlast := (mem_Icc.mp (hall (k-1) (by omega) : a+(k-1)*d ∈ Icc 1 u)).2
    have hstep := Nat.mul_le_mul_left (k-1) hd
    simp only [Nat.mul_one] at hstep
    omega
  have hlow := card_le_r (Subset.rfl : Icc 1 u ⊆ Icc 1 u) hf
  have hup := block_upper k u hk
  rw [Nat.div_eq_of_lt hu,Nat.sub_zero] at hup
  exact le_antisymm hup (by simpa using hlow)

theorem saturation_large_quotient {k q u : ℕ} (hk : 1 < k) (hq : k ≤ q) :
    r k (q*k+u) ≠ q*k+u-q := by
  intro hr
  by_cases htwo : k=2
  · subst k
    have h := r_two_le_one (q*2+u)
    omega
  · obtain ⟨H,_,_⟩ := holes_of_extremal_remainder hk (by omega) hr
    have gap (i : ℕ) (hi : i+1 < q) : H.x (i+1) ≤ H.x i+1 := by
      have hb := H.gap_le hk i hi
      by_contra! h
      let g := H.x (i+1)-H.x i
      exact (H.adjacent_avoids_divisor hk i g hi (by dsimp [g]; omega)
        (by dsimp [g]; omega)) (dvd_refl _)
    have h₀ := (H.location 0 (by omega)).2
    have h₂ := (H.location 2 (by omega)).1
    have h₁₀ := gap 0 (by omega)
    have h₂₁ := gap 1 (by omega)
    change H.x 1 ≤ H.x 0+1 at h₁₀
    change H.x 2 ≤ H.x 1+1 at h₂₁
    simp only [Nat.zero_add,Nat.one_mul] at h₀
    omega

theorem saturation_one_of_short_or_odd {k u : ℕ} (hk : 1 < k) (hu : u < k)
    (cond : u < k-1 ∨ Odd k) : r k (k+u) = k+u-1 := by
  classical
  let I := Icc 1 (k+u)
  let S := I.erase k
  have hmem : k∈I := mem_Icc.mpr ⟨by omega,by omega⟩
  have hsub : S ⊆ I := erase_subset _ _
  have hfree : (S : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff hk).mpr
    rintro ⟨a,d,hd,hall⟩
    have ha : a∈I := hsub (by simpa using hall 0 (by omega))
    have hstart := (mem_Icc.mp ha).1
    have hlast := (mem_Icc.mp (hsub (hall (k-1) (by omega)))).2
    have hd2 : d ≤ 2 := by
      by_contra! hh
      have hmul := Nat.mul_le_mul_left (k-1) hh
      omega
    have missing (i : ℕ) (hi : i < k) (he : a+i*d=k) : False := by
      have h := (mem_erase.mp (hall i hi : a+i*d∈S)).1
      exact h he
    rcases eq_or_lt_of_le hd2 with he | he
    · subst d
      have ha1 : a=1 := by omega
      rcases cond with hs | ⟨j,hj⟩
      · omega
      · exact missing j (by omega) (by omega)
    · have hd1 : d=1 := by omega
      subst d
      simp only [Nat.mul_one] at hlast
      exact missing (k-a) (by omega) (by simp only [Nat.mul_one]; omega)
  have hcard : S.card=k+u-1 := by
    change (I.erase k).card=k+u-1
    rw [card_erase_of_mem hmem]
    simp [I]
  have hlo := card_le_r hsub hfree
  rw [hcard] at hlo
  have hup := block_upper k (k+u) hk
  have hdiv : (k+u)/k=1 := by
    rw [show k+u=k*1+u by omega,Nat.mul_add_div (by omega : 0 < k),Nat.div_eq_of_lt hu]
  rw [hdiv] at hup
  exact le_antisymm hup hlo

theorem saturation_one_quotient {k u : ℕ} (hk : 1 < k) (hu : u < k) :
    r k (k+u)=k+u-1 ↔ u < k-1 ∨ Odd k := by
  refine ⟨?_,saturation_one_of_short_or_odd hk hu⟩
  intro hr
  by_cases hs : u < k-1
  · exact Or.inl hs
  · right
    have he : r k (1*k+u) = 1*k+u-1 := by simpa using hr
    obtain ⟨H,hlast,hit⟩ := holes_of_extremal_remainder hk (q := 1) (by decide) he
    have hfirst := (H.location 0 (by decide)).2
    have hx : H.x 0=k := by
      simp only [Nat.one_mul,Nat.zero_add,Nat.sub_self] at hlast hfirst
      omega
    obtain ⟨i,hi,j,_,hh⟩ := hit 1 2 (by decide) (by decide) (by simp only [Nat.one_mul]; omega)
    rw [show i=0 by omega,hx] at hh
    exact ⟨j,by omega⟩

end Erdos142Mersenne

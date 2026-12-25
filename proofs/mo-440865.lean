import OMAStatements.S_mo_440865
import Mathlib

namespace OMA.P_mo_440865

open OMA.S_mo_440865

lemma addCharP_zero (p : ℕ) : addCharP p 0 = 1 := by
  simp [addCharP]

lemma addCharP_add (p : ℕ) [Fact p.Prime] (x y : ZMod p) :
    addCharP p (x + y) = addCharP p x * addCharP p y := by
  have hp : 0 < p := (Fact.out : Nat.Prime p).pos
  have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hp)
  unfold addCharP
  rw [← Complex.exp_add]
  have hval : (x + y).val = (x.val + y.val) % p := ZMod.val_add x y
  set q := (x.val + y.val) / p
  have hdiv : x.val + y.val = p * q + (x + y).val := by
    rw [hval]; exact (Nat.div_add_mod (x.val + y.val) p).symm
  have hcast : ((x.val : ℂ) + (y.val : ℂ)) = ((x + y).val : ℂ) + (q : ℂ) * (p : ℂ) := by
    have : (x.val : ℂ) + (y.val : ℂ) = ((x.val + y.val : ℕ) : ℂ) := by push_cast; rfl
    rw [this, hdiv]; push_cast; ring
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (p : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (y.val : ℂ) / (p : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((x + y).val : ℂ) / (p : ℂ) +
        (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have hsum : 2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (p : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (y.val : ℂ) / (p : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((x.val : ℂ) + (y.val : ℂ)) / (p : ℂ) := by ring
    rw [hsum, hcast]; field_simp [hpc]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma sum_addCharP (p : ℕ) [Fact p.Prime] (b : ZMod p) :
    ∑ z : ZMod p, addCharP p (b * z) = if b = 0 then (p : ℂ) else 0 := by
  have hp : Nat.Prime p := Fact.out
  have hpc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  by_cases hb : b = 0
  · subst hb; simp [addCharP_zero, Finset.sum_const, nsmul_eq_mul, ZMod.card]
  · simp only [hb, ite_false]
    have hmul : addCharP p b * ∑ z : ZMod p, addCharP p (b * z) =
        ∑ z : ZMod p, addCharP p (b * z) := by
      rw [Finset.mul_sum]
      calc ∑ z : ZMod p, addCharP p b * addCharP p (b * z)
          = ∑ z : ZMod p, addCharP p (b * (z + 1)) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [← addCharP_add]; congr 1; ring
        _ = ∑ z : ZMod p, addCharP p (b * z) :=
            Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ fun _ => rfl
    have hne1 : addCharP p b ≠ 1 := by
      intro h1
      unfold addCharP at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hrat : (b.val : ℂ) / (p : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ h2pi
        have : 2 * (Real.pi : ℂ) * Complex.I * (b.val : ℂ) / (p : ℂ) =
            2 * (Real.pi : ℂ) * Complex.I * ((b.val : ℂ) / (p : ℂ)) := by ring
        rw [← this, hn]; ring
      have heq_c : (b.val : ℂ) = (n : ℂ) * (p : ℂ) := (div_eq_iff hpc).mp hrat
      have heq_z : (b.val : ℤ) = n * (p : ℤ) := by exact_mod_cast heq_c
      have hlt : b.val < p := ZMod.val_lt b
      have hpos : 0 < b.val := Nat.pos_of_ne_zero fun h0 => hb ((ZMod.val_eq_zero b).mp h0)
      have hlo : (0 : ℤ) < n * (p : ℤ) := by omega
      have hhi : n * (p : ℤ) < (p : ℤ) := by omega
      have hpz : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
      have hn1 : 1 ≤ n := Int.lt_iff_add_one_le.mp (pos_of_mul_pos_left hlo hpz.le)
      nlinarith
    have hfac : (addCharP p b - 1) * ∑ z : ZMod p, addCharP p (b * z) = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)

end OMA.P_mo_440865

open OMA.P_mo_440865 OMA.S_mo_440865 in
theorem OMA.solution : type_of% @OMA.S_mo_440865.main := by
  intro p _ x y b b₁ b₂ f g h hp2
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hp_prime : Nat.Prime p := Fact.out
    have := Nat.le_of_dvd (by norm_num) hd
    have := hp_prime.two_le
    omega
  have hFF : weilF p (weilF p f) y = (p : ℂ) * f (-y) := by
    unfold weilF
    calc ∑ u : ZMod p, addCharP p (2 * u * y) * ∑ z : ZMod p, addCharP p (2 * z * u) * f z
        = ∑ u : ZMod p, ∑ z : ZMod p, addCharP p (2 * u * (y + z)) * f z := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← mul_assoc, ← addCharP_add]; congr 2; ring
      _ = ∑ z : ZMod p, (∑ u : ZMod p, addCharP p ((2 * (y + z)) * u)) * f z := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => by congr 2; ring
      _ = ∑ z : ZMod p, (if 2 * (y + z) = 0 then (p : ℂ) else 0) * f z := by
          refine Finset.sum_congr rfl fun z _ => by rw [sum_addCharP]
      _ = (p : ℂ) * f (-y) := by
          rw [Finset.sum_eq_single (-y)]
          · simp
          · intro z _ hz
            have hne : 2 * (y + z) ≠ 0 := by
              intro h0
              have hyz : y + z = 0 := (mul_eq_zero.mp h0).resolve_left h2ne
              exact hz (eq_neg_of_add_eq_zero_right hyz)
            simp [hne]
          · intro hn; exact absurd (Finset.mem_univ _) hn
  refine ⟨⟨addCharP_zero p, addCharP_add p x y⟩,
    sum_addCharP p b,
    ⟨by unfold evenPart oddPart; ring,
     by unfold evenPart; simp [neg_neg, add_comm],
     by unfold oddPart; simp [neg_neg]; ring⟩,
    ?_, ?_, ?_, ?_, hFF, ?_, ?_⟩
  · intro hg hh hsum
    constructor
    · funext z; unfold evenPart
      rw [hsum z, hsum (-z), hg z, hh z]; ring
    · funext z; unfold oddPart
      rw [hsum z, hsum (-z), hg z, hh z]; ring
  · constructor
    · funext z; simp [weilT, addCharP_zero]
    · funext z; simp only [weilT, ← mul_assoc, ← addCharP_add]; congr 2; ring
  · intro hf z; simp only [weilT, neg_sq, hf z]
  · intro hf z; simp only [weilT, neg_sq, hf z, mul_neg]
  · intro hf; rw [hFF, hf y]
  · intro hf; rw [hFF, hf y]; ring

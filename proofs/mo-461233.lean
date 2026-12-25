import OMAStatements.S_mo_461233
import Mathlib

open OMA.S_mo_461233

theorem OMA.solution : type_of% @OMA.S_mo_461233.main := by
  intro d r hd
  have hle : ∀ x y : ℝ, Approx d r x y → y ≤ x := by
    intro x y hxy
    by_contra hlt
    push Not at hlt
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hgt1 : (1 : ℝ) < Real.exp (2 * (d : ℝ) * (y - x)) :=
      Real.one_lt_exp_iff.mpr (by nlinarith)
    rcases hxy 2 (by norm_num) with ⟨D₁, I₁, _, _, hD₁, hI₁, _, _, heq₁⟩
    have hlt_nat : I₁ ^ 2 < D₁ ^ d := by
      have hI1_pos : (0 : ℝ) < (I₁ : ℝ) ^ 2 := by positivity
      have hreal : ((I₁ ^ 2 : ℕ) : ℝ) < ((D₁ ^ d : ℕ) : ℝ) := by
        push_cast
        nlinarith
      exact_mod_cast hreal
    have hex_p : ∃ p : ℕ, p.Prime ∧ padicValNat p (I₁ ^ 2) < padicValNat p (D₁ ^ d) := by
      by_contra hall
      push Not at hall
      have hdvd : D₁ ^ d ∣ I₁ ^ 2 := by
        rw [Nat.dvd_iff_prime_pow_dvd_dvd]
        intro p k hp hpk
        have hle_k : k ≤ padicValNat p (D₁ ^ d) := by
          haveI : Fact p.Prime := ⟨hp⟩
          exact (padicValNat_dvd_iff_le (by positivity)).mp hpk
        have hle_I : k ≤ padicValNat p (I₁ ^ 2) := hle_k.trans (hall p hp)
        haveI : Fact p.Prime := ⟨hp⟩
        exact (padicValNat_dvd_iff_le (by positivity)).mpr hle_I
      have := Nat.le_of_dvd (by positivity) hdvd
      omega
    rcases hex_p with ⟨p, hp, hvp⟩
    haveI : Fact p.Prime := ⟨hp⟩
    rcases hxy p hp.one_lt with ⟨D, I, T, u, hD, hI, hunit, hdet, heq⟩
    have hndvd : ¬ p ∣ D := by
      intro hpD
      have hzero : (D : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff D p).mpr hpD
      rw [hzero, zero_mul] at hdet
      rw [hdet] at hunit
      exact not_isUnit_zero hunit
    have hnat_eq : D₁ ^ d * I ^ 2 = I₁ ^ 2 * D ^ d := by
      have hreal : ((D₁ ^ d * I ^ 2 : ℕ) : ℝ) = ((I₁ ^ 2 * D ^ d : ℕ) : ℝ) := by
        push_cast
        have h1 : Real.exp (2 * (d : ℝ) * (y - x)) * (I₁ : ℝ) ^ 2 * (I : ℝ) ^ 2 =
            (D₁ : ℝ) ^ d * (I : ℝ) ^ 2 := by rw [heq₁]
        have h2 : Real.exp (2 * (d : ℝ) * (y - x)) * (I : ℝ) ^ 2 * (I₁ : ℝ) ^ 2 =
            (D : ℝ) ^ d * (I₁ : ℝ) ^ 2 := by rw [heq]
        linarith
      exact_mod_cast hreal
    have hval := congrArg (padicValNat p) hnat_eq
    rw [padicValNat.mul (by positivity) (by positivity),
        padicValNat.mul (by positivity) (by positivity),
        padicValNat.pow D d,
        padicValNat.eq_zero_of_not_dvd hndvd,
        mul_zero, add_zero] at hval
    omega
  refine ⟨fun x y hxy hyx => le_antisymm (hle y x hyx) (hle x y hxy), ?_⟩
  intro A h S B hcov
  constructor
  · intro ha b _; exact ha b
  · intro hb a
    rcases hcov a with ⟨b, hbS, h1, h2⟩
    have : h a = h b := le_antisymm (hle _ _ h2) (hle _ _ h1)
    rw [this]; exact hb b hbS

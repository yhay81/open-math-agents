import OMAStatements.S_mo_331720
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Nat.Log

open OMA.S_mo_331720 ArithmeticFunction

private lemma norm_twisted_le (N : ℕ) (t : ℝ) :
    ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
        (Λ n : ℂ) * (n : ℂ) ^ (-(2 * t : ℂ) * Complex.I)‖ ≤
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n), Λ n := by
  calc
    ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
        (Λ n : ℂ) * (n : ℂ) ^ (-(2 * t : ℂ) * Complex.I)‖
      ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
          ‖(Λ n : ℂ) * (n : ℂ) ^ (-(2 * t : ℂ) * Complex.I)‖ := norm_sum_le _ _
    _ = ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n), Λ n := by
        refine Finset.sum_congr rfl (fun n hn => ?_)
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
        have hcpow : ‖(n : ℂ) ^ (-(2 * t : ℂ) * Complex.I)‖ = 1 := by
          have hne : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          rw [Complex.cpow_def_of_ne_zero hne, Complex.norm_exp]
          have him : (Complex.log (n : ℂ)).im = 0 := by
            have hcast : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
            rw [hcast, ← Complex.ofReal_log (le_of_lt hn_pos), Complex.ofReal_im]
          have hre : (Complex.log (n : ℂ) * (-(2 * (t : ℂ)) * Complex.I)).re = 0 := by
            simp [Complex.mul_re, him]
          rw [hre, Real.exp_zero]
        rw [hcpow, mul_one]

private lemma higher_prime_power_sum_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n), Λ n) ≤
      Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  let S := (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n ∧ IsPrimePow n)
  have hsum_S :
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n), Λ n) = ∑ n ∈ S, Λ n := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro n hn
      simp only [S, Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.1⟩
    · intro n hn hnot
      simp only [S, Finset.mem_filter] at hn hnot
      have hnp : ¬ IsPrimePow n := fun hpp => hnot ⟨hn.1, hn.2, hpp⟩
      exact vonMangoldt_eq_zero_iff.mpr hnp
  rw [hsum_S]
  let P := (Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime
  let T : Finset (Σ p : ℕ, ℕ) := P.sigma (fun p => Finset.Icc 2 (Nat.log p N))
  have hS_sub : S ⊆ T.image (fun x => x.1 ^ x.2) := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnN⟩, hnotp, hpp⟩ := hn
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hk, rfl⟩ := hpp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      rw [pow_one] at hnotp
      exact hnotp hp
    have hp2 : 2 ≤ p := hp.two_le
    have hp_sq : p ^ 2 ≤ N := le_trans (Nat.pow_le_pow_right (by omega) hk2) hnN
    have hp_sqrt : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by rwa [sq] at hp_sq)
    have hk_log : k ≤ Nat.log p N := Nat.le_log_of_pow_le hp.one_lt hnN
    rw [Finset.mem_image]
    refine ⟨⟨p, k⟩, ?_, rfl⟩
    simp only [T, P, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨⟨hp2, hp_sqrt⟩, hp⟩, hk2, hk_log⟩
  have hle_T : ∑ n ∈ S, Λ n ≤ ∑ x ∈ T, Λ (x.1 ^ x.2) := by
    calc
      ∑ n ∈ S, Λ n
        ≤ ∑ n ∈ T.image (fun x => x.1 ^ x.2), Λ n :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => vonMangoldt_nonneg)
      _ ≤ ∑ x ∈ T, Λ (x.1 ^ x.2) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => vonMangoldt_nonneg)
  have hT_bound : ∑ x ∈ T, Λ (x.1 ^ x.2) ≤ (Nat.sqrt N : ℝ) * Real.log (N : ℝ) := by
    rw [Finset.sum_sigma]
    have hinner : ∀ p ∈ P, ∑ k ∈ Finset.Icc 2 (Nat.log p N), Λ (p ^ k) ≤ Real.log (N : ℝ) := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
      obtain ⟨⟨hp2, _⟩, hprime⟩ := hp
      have hterm : ∀ k ∈ Finset.Icc 2 (Nat.log p N), Λ (p ^ k) = Real.log (p : ℝ) := by
        intro k hk
        simp only [Finset.mem_Icc] at hk
        rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hprime]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcard_le : ((Nat.log p N + 1 - 2 : ℕ) : ℝ) ≤ (Nat.log p N : ℝ) := by
        exact_mod_cast (by omega : Nat.log p N + 1 - 2 ≤ Nat.log p N)
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      have hpow_le : (p : ℝ) ^ (Nat.log p N) ≤ (N : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self p (by omega)
      have hpow_pos : (0 : ℝ) < (p : ℝ) ^ (Nat.log p N) := by
        exact pow_pos (by exact_mod_cast (by omega : 0 < p)) _
      calc
        ((Nat.log p N + 1 - 2 : ℕ) : ℝ) * Real.log (p : ℝ)
          ≤ (Nat.log p N : ℝ) * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right hcard_le hlogp_nn
        _ = Real.log ((p : ℝ) ^ (Nat.log p N)) := (Real.log_pow (p : ℝ) (Nat.log p N)).symm
        _ ≤ Real.log (N : ℝ) := Real.log_le_log hpow_pos hpow_le
    calc
      ∑ p ∈ P, ∑ k ∈ Finset.Icc 2 (Nat.log p N), Λ (p ^ k)
        ≤ ∑ _p ∈ P, Real.log (N : ℝ) := Finset.sum_le_sum hinner
      _ = (P.card : ℝ) * Real.log (N : ℝ) := by simp
      _ ≤ (Nat.sqrt N : ℝ) * Real.log (N : ℝ) := by
          have hP_card : P.card ≤ Nat.sqrt N := by
            calc
              P.card ≤ (Finset.Icc 2 (Nat.sqrt N)).card := Finset.card_filter_le _ _
              _ = Nat.sqrt N + 1 - 2 := Nat.card_Icc 2 (Nat.sqrt N)
              _ ≤ Nat.sqrt N := by omega
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hP_card)
            (Real.log_nonneg (by exact_mod_cast hN))
  have hsqrt_le : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg (Nat.sqrt N))]
    apply Real.sqrt_le_sqrt
    have hsq : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    exact_mod_cast (by rwa [sq])
  calc
    ∑ n ∈ S, Λ n ≤ (Nat.sqrt N : ℝ) * Real.log (N : ℝ) := le_trans hle_T hT_bound
    _ ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_right hsqrt_le (Real.log_nonneg (by exact_mod_cast hN))

theorem OMA.solution : type_of% @OMA.S_mo_331720.main := by
  refine ⟨norm_twisted_le, higher_prime_power_sum_le, ?_⟩
  intro N t hN
  exact le_trans (norm_twisted_le N t) (higher_prime_power_sum_le N hN)

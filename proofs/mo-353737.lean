import OMAStatements.S_mo_353737
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace OMA_Helpers

private noncomputable def fSeq (n : ℕ) : (Fin 2 × ℝ) → (Fin 3 → ℝ)
  | (⟨0, _⟩, t) => ![t, 0, 0]
  | (⟨1, _⟩, t) => ![0, t, 1 / ((n : ℝ) + 1)]

private def gLim : (Fin 2 × ℝ) → (Fin 3 → ℝ)
  | (⟨0, _⟩, t) => ![t, 0, 0]
  | (⟨1, _⟩, t) => ![0, t, 0]

private lemma fSeq_injective (n : ℕ) : Function.Injective (fSeq n) := by
  rintro ⟨i₁, t₁⟩ ⟨i₂, t₂⟩ h
  fin_cases i₁ <;> fin_cases i₂
  · have h0 := congrFun h 0
    simp [fSeq] at h0
    exact Prod.ext rfl h0
  · have h2 := congrFun h 2
    simp [fSeq] at h2
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    linarith [div_pos one_pos hpos]
  · have h2 := congrFun h 2
    simp [fSeq] at h2
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    linarith [div_pos one_pos hpos]
  · have h1 := congrFun h 1
    simp [fSeq] at h1
    exact Prod.ext rfl h1

private lemma fSeq_geodesic (n : ℕ) (i : Fin 2) :
    ∃ (p v : Fin 3 → ℝ),
      (∑ k : Fin 3, (v k) ^ 2 = 1) ∧ ∀ t : ℝ, fSeq n (i, t) = fun k => p k + t * v k := by
  fin_cases i
  · refine ⟨![0, 0, 0], ![1, 0, 0], ?_, ?_⟩
    · simp [Fin.sum_univ_three]
    · intro t; ext k; fin_cases k <;> simp [fSeq]
  · refine ⟨![0, 0, 1 / ((n : ℝ) + 1)], ![0, 1, 0], ?_, ?_⟩
    · simp [Fin.sum_univ_three]
    · intro t; ext k; fin_cases k <;> simp [fSeq]

private lemma fSeq_tendstoUniformly : TendstoUniformly fSeq gLim Filter.atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn ⟨i, t⟩
  rw [dist_pi_lt_iff hε]
  intro k
  fin_cases i
  · simp [fSeq, gLim, hε]
  · fin_cases k
    · simp [fSeq, gLim, hε]
    · simp [fSeq, gLim, hε]
    · simp only [fSeq, gLim, Real.dist_eq]
      change |(0 : ℝ) - 1 / ((n : ℝ) + 1)| < ε
      rw [zero_sub, abs_neg]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [abs_of_pos (div_pos one_pos hpos), div_lt_iff₀ hpos]
      have h1 : (1 : ℝ) / ε < (N : ℝ) := hN
      have h2 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have h3 : (1 : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp h1
      nlinarith

private lemma gLim_not_injective : ¬ Function.Injective gLim := by
  intro hinj
  have heq : gLim (0, 0) = gLim (1, 0) := by
    ext k; fin_cases k <;> simp [gLim]
  have hpair := hinj heq
  have h01 : (0 : Fin 2) = 1 := congrArg Prod.fst hpair
  exact absurd h01 (by decide)

end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353737.main) := by
  intro h
  exact OMA_Helpers.gLim_not_injective
    (h OMA_Helpers.fSeq OMA_Helpers.gLim
      OMA_Helpers.fSeq_injective
      OMA_Helpers.fSeq_geodesic
      OMA_Helpers.fSeq_tendstoUniformly)

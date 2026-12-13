import OMAStatements.S_mo_216101
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.P_mo_216101

private lemma sqrt_sum_sq_sub_le (a b c d : ℝ) :
    Real.sqrt (a ^ 2 + b ^ 2) - Real.sqrt (c ^ 2 + d ^ 2) ≤ |a - c| + |b - d| := by
  have h1 : |c| ≤ Real.sqrt (c ^ 2 + d ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h2 : |d| ≤ Real.sqrt (c ^ 2 + d ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hrhs_nn : 0 ≤ Real.sqrt (c ^ 2 + d ^ 2) + (|a - c| + |b - d|) := by positivity
  suffices h : Real.sqrt (a ^ 2 + b ^ 2) ≤ Real.sqrt (c ^ 2 + d ^ 2) + (|a - c| + |b - d|) by
    linarith
  rw [← Real.sqrt_sq hrhs_nn]
  apply Real.sqrt_le_sqrt
  have hsq : Real.sqrt (c ^ 2 + d ^ 2) ^ 2 = c ^ 2 + d ^ 2 :=
    Real.sq_sqrt (by positivity)
  have ha : c * (a - c) ≤ |c| * |a - c| := by
    calc c * (a - c) ≤ |c * (a - c)| := le_abs_self _
      _ = |c| * |a - c| := abs_mul c (a - c)
  have hb : d * (b - d) ≤ |d| * |b - d| := by
    calc d * (b - d) ≤ |d * (b - d)| := le_abs_self _
      _ = |d| * |b - d| := abs_mul d (b - d)
  have habs_a : (a - c) ^ 2 = |a - c| ^ 2 := (sq_abs (a - c)).symm
  have habs_b : (b - d) ^ 2 = |b - d| ^ 2 := (sq_abs (b - d)).symm
  nlinarith [abs_nonneg (a - c), abs_nonneg (b - d), h1, h2, hsq, ha, hb, habs_a, habs_b]

private lemma abs_sqrt_sum_sq_sub_le (a b c d : ℝ) :
    |Real.sqrt (a ^ 2 + b ^ 2) - Real.sqrt (c ^ 2 + d ^ 2)| ≤ |a - c| + |b - d| := by
  rw [abs_le]
  constructor
  · have := sqrt_sum_sq_sub_le c d a b
    rw [abs_sub_comm c a, abs_sub_comm d b] at this
    linarith
  · exact sqrt_sum_sq_sub_le a b c d

end OMA.P_mo_216101

theorem OMA.solution : type_of% @OMA.S_mo_216101.main := by
  intro c₁ c₂ s σ₁ σ₂ hc₁ hσ₁ hσ₂ hbv₁ hbv₂
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have h1 := hσ₁ x
    have h2 := hσ₂ x
    have hc₂ : 0 ≤ c₂ := by linarith [h1.1, h1.2]
    constructor
    · rw [← Real.sqrt_sq (le_of_lt hc₁), ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      apply Real.sqrt_le_sqrt
      nlinarith [h1.1, h2.1]
    · rw [← Real.sqrt_sq hc₂, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      apply Real.sqrt_le_sqrt
      nlinarith [h1.1, h1.2, h2.1, h2.2]
  · change eVariationOn (fun x => Real.sqrt (σ₁ x ^ 2 + σ₂ x ^ 2)) s ≠ ⊤
    have hle : eVariationOn (fun x => Real.sqrt (σ₁ x ^ 2 + σ₂ x ^ 2)) s ≤
        eVariationOn σ₁ s + eVariationOn σ₂ s := by
      unfold eVariationOn
      apply iSup_le
      rintro ⟨n, u, hu_mono, hu_mem⟩
      have hterm : ∀ i ∈ Finset.range n,
          edist (Real.sqrt (σ₁ (u (i + 1)) ^ 2 + σ₂ (u (i + 1)) ^ 2))
            (Real.sqrt (σ₁ (u i) ^ 2 + σ₂ (u i) ^ 2)) ≤
          edist (σ₁ (u (i + 1))) (σ₁ (u i)) + edist (σ₂ (u (i + 1))) (σ₂ (u i)) := by
        intro i _
        rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
        apply ENNReal.ofReal_le_ofReal
        simp only [Real.dist_eq]
        exact OMA.P_mo_216101.abs_sqrt_sum_sq_sub_le _ _ _ _
      calc
        ∑ i ∈ Finset.range n,
            edist (Real.sqrt (σ₁ (u (i + 1)) ^ 2 + σ₂ (u (i + 1)) ^ 2))
              (Real.sqrt (σ₁ (u i) ^ 2 + σ₂ (u i) ^ 2))
            ≤ ∑ i ∈ Finset.range n,
                (edist (σ₁ (u (i + 1))) (σ₁ (u i)) + edist (σ₂ (u (i + 1))) (σ₂ (u i))) :=
              Finset.sum_le_sum hterm
        _ = (∑ i ∈ Finset.range n, edist (σ₁ (u (i + 1))) (σ₁ (u i))) +
              (∑ i ∈ Finset.range n, edist (σ₂ (u (i + 1))) (σ₂ (u i))) :=
              Finset.sum_add_distrib
        _ ≤ (⨆ p : ℕ × {v : ℕ → ℝ // Monotone v ∧ ∀ i, v i ∈ s},
              ∑ i ∈ Finset.range p.1, edist (σ₁ (p.2.1 (i + 1))) (σ₁ (p.2.1 i))) +
            (⨆ p : ℕ × {v : ℕ → ℝ // Monotone v ∧ ∀ i, v i ∈ s},
              ∑ i ∈ Finset.range p.1, edist (σ₂ (p.2.1 (i + 1))) (σ₂ (p.2.1 i))) := by
              apply add_le_add
              · exact le_iSup
                  (fun p : ℕ × {v : ℕ → ℝ // Monotone v ∧ ∀ i, v i ∈ s} =>
                    ∑ i ∈ Finset.range p.1, edist (σ₁ (p.2.1 (i + 1))) (σ₁ (p.2.1 i)))
                  ⟨n, ⟨u, hu_mono, hu_mem⟩⟩
              · exact le_iSup
                  (fun p : ℕ × {v : ℕ → ℝ // Monotone v ∧ ∀ i, v i ∈ s} =>
                    ∑ i ∈ Finset.range p.1, edist (σ₂ (p.2.1 (i + 1))) (σ₂ (p.2.1 i)))
                  ⟨n, ⟨u, hu_mono, hu_mem⟩⟩
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hbv₁, hbv₂⟩) hle
  · intro x
    have hpos : 0 < σ₁ x ^ 2 + σ₂ x ^ 2 := by nlinarith [(hσ₁ x).1, (hσ₂ x).1]
    have hsq : Real.sqrt (σ₁ x ^ 2 + σ₂ x ^ 2) ^ 2 = σ₁ x ^ 2 + σ₂ x ^ 2 :=
      Real.sq_sqrt (le_of_lt hpos)
    have hne : Real.sqrt (σ₁ x ^ 2 + σ₂ x ^ 2) ≠ 0 := by positivity
    rw [div_pow, div_pow, ← add_div, hsq, div_self (ne_of_gt hpos)]

import OMAStatements.S_mo_400809
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_400809.main := by
  intro t ht0 ht1
  have hmem_front : ∀ p : ℝ × ℝ,
      (t ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) →
      (p.1 = t ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1) →
      p ∈ frontier (OMA.S_mo_400809.A \ OMA.S_mo_400809.B t) := by
    intro ⟨x, y⟩ ⟨hxt, hx1, hy0, hy1⟩ hbd
    constructor
    · rw [Metric.mem_closure_iff]
      intro ε hε
      let δ : ℝ := min (ε / 2) ((1 - t) / 2)
      have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
      have hδlt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hδ1t : δ ≤ (1 - t) / 2 := min_le_right _ _
      refine ⟨(if x = t then x + δ else x, y), ?_, ?_⟩
      · refine ⟨⟨⟨?_, ?_⟩, hy0, hy1⟩, ?_⟩
        · by_cases hx : x = t <;> simp [hx] <;> linarith
        · by_cases hx : x = t <;> simp [hx] <;> linarith
        · simp only [OMA.S_mo_400809.B, Set.mem_prod, Set.mem_Icc, not_and_or, not_le]
          left; right
          by_cases hx : x = t <;> simp [hx]
          · linarith
          · exact lt_of_le_of_ne hxt (Ne.symm hx)
      · by_cases hx : x = t
        · simp [hx, Prod.dist_eq, abs_of_pos hδpos, hδlt]; exact hε
        · simp [hx, dist_self, hε]
    · intro hint
      have hnhds : OMA.S_mo_400809.A \ OMA.S_mo_400809.B t ∈ nhds (x, y) :=
        mem_interior_iff_mem_nhds.mp hint
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      let δ : ℝ := ε / 2
      have hδpos : 0 < δ := by dsimp [δ]; linarith
      have hδlt : δ < ε := by dsimp [δ]; linarith
      rcases hbd with h | h | h | h
      · have hm : (x - δ, y) ∈ Metric.ball (x, y) ε := by
          simp [Metric.mem_ball, Prod.dist_eq, abs_of_pos hδpos, hδlt]; exact hε
        by_cases htp : t = 0
        · have hma := (hball hm).1.1.1
          linarith
        · have hpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm htp)
          let δ' : ℝ := min (ε / 2) (t / 2)
          have hδ'pos : 0 < δ' := lt_min (by linarith) (by linarith)
          have hδ'lt : δ' < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
          have hδ't : δ' ≤ t / 2 := min_le_right _ _
          have hm' : (x - δ', y) ∈ Metric.ball (x, y) ε := by
            simp [Metric.mem_ball, Prod.dist_eq, abs_of_pos hδ'pos, hδ'lt]; exact hε
          exact (hball hm').2 ⟨⟨by linarith, by linarith⟩, hy0, hy1⟩
      · have hm : (x + δ, y) ∈ Metric.ball (x, y) ε := by
          simp [Metric.mem_ball, Prod.dist_eq, abs_of_pos hδpos, hδlt]; exact hε
        have hma := (hball hm).1.1.2
        linarith
      · have hm : (x, y - δ) ∈ Metric.ball (x, y) ε := by
          simp [Metric.mem_ball, Prod.dist_eq, abs_of_pos hδpos, hδlt]; exact hε
        have hma := (hball hm).1.2.1
        linarith
      · have hm : (x, y + δ) ∈ Metric.ball (x, y) ε := by
          simp [Metric.mem_ball, Prod.dist_eq, abs_of_pos hδpos, hδlt]; exact hε
        have hma := (hball hm).1.2.2
        linarith
  refine ⟨t, 0, 1 - t, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · exact hmem_front (t, 0) ⟨le_rfl, by linarith, le_rfl, by norm_num⟩ (Or.inl rfl)
  · have := hmem_front (1, 0) ⟨by linarith, le_rfl, le_rfl, by norm_num⟩ (Or.inr (Or.inl rfl))
    convert this using 2; ring
  · have := hmem_front (t, 1 - t) ⟨le_rfl, by linarith, by linarith, by linarith⟩ (Or.inl rfl)
    convert this using 2; ring
  · have := hmem_front (1, 1 - t) ⟨by linarith, le_rfl, by linarith, by linarith⟩ (Or.inr (Or.inl rfl))
    convert this using 2 <;> ring
  · simp only [OMA.S_mo_400809.B, Set.mem_prod, Set.mem_Icc, not_and_or, not_le]
    left; right; linarith

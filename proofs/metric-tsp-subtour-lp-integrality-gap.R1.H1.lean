import OMAReductions.R_metric_tsp_subtour_lp_integrality_gap_R1

/-!
# Positive homogeneity of `sep` and `tsp`

Proves `OMA.R_metric_tsp_subtour_lp_integrality_gap_R1.H1`: for every `a ≥ 0`,
scaling edge costs by `a` scales both `sep` and `tsp` by `a`, without assuming
feasibility or attainment. When `a = 0`, any nonempty set of scaled values is `{0}`
and an empty set has `sInf ∅ = 0`. When `a > 0`, `Real.sInf_smul_of_nonneg` applies
directly to the scaled sets (and `sInf ∅ = 0` covers the empty case).
-/

open OMA.S_metric_tsp_subtour_lp_integrality_gap
open scoped Pointwise

private lemma sInf_mul_image (a : ℝ) (ha : 0 ≤ a) (S : Set ℝ) :
    sInf ((fun t => a * t) '' S) = a * sInf S := by
  by_cases ha0 : a = 0
  · subst ha0
    simp only [zero_mul]
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · have : (fun _ : ℝ => (0 : ℝ)) '' S = {0} := hne.image_const 0
      rw [this, csInf_singleton]
  · have hsmul : ((fun t => a * t) '' S) = a • S := by
      ext y; simp [Set.mem_smul_set, smul_eq_mul]
    rw [hsmul, Real.sInf_smul_of_nonneg ha, smul_eq_mul]

private lemma list_map_mul_sum {n : ℕ} (a : ℝ) (c : Sym2 (Fin n) → ℝ) (l : List (Sym2 (Fin n))) :
    (l.map fun e => a * c e).sum = a * (l.map c).sum := by
  induction l with
  | nil => simp
  | cons e es ih => simp [ih, mul_add]

theorem OMA.solution : OMA.R_metric_tsp_subtour_lp_integrality_gap_R1.H1 := by
  intro n c a ha
  constructor
  · unfold sep
    have hset : {s : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsSubtourFeasible n x ∧
          s = ∑ e ∈ completeEdges n, (a * c e) * x e} =
        (fun t => a * t) '' {s : ℝ | ∃ x : Sym2 (Fin n) → ℝ, IsSubtourFeasible n x ∧
          s = ∑ e ∈ completeEdges n, c e * x e} := by
      ext s
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨∑ e ∈ completeEdges n, c e * x e, ⟨x, hx, rfl⟩, ?_⟩
        dsimp only
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by ring
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨x, hx, ?_⟩
        dsimp only
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by ring
    rw [hset, sInf_mul_image a ha]
  · unfold tsp
    have hset : {t : ℝ | ∃ (v : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk v v),
          p.IsHamiltonianCycle ∧ t = (p.edges.map fun e => a * c e).sum} =
        (fun s => a * s) '' {t : ℝ | ∃ (v : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk v v),
          p.IsHamiltonianCycle ∧ t = (p.edges.map c).sum} := by
      ext t
      constructor
      · rintro ⟨v, p, hp, rfl⟩
        exact ⟨(p.edges.map c).sum, ⟨v, p, hp, rfl⟩, (list_map_mul_sum a c p.edges).symm⟩
      · rintro ⟨_, ⟨v, p, hp, rfl⟩, rfl⟩
        exact ⟨v, p, hp, (list_map_mul_sum a c p.edges).symm⟩
    rw [hset, sInf_mul_image a ha]

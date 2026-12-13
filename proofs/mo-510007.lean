import OMAStatements.S_mo_510007
import Mathlib.Topology.Order.IntermediateValue

/-!
# Proof of connected components of (ℝ \ {0})^n

Two points in `(ℝ \ {0})^n` lie in the same connected component iff they have the same sign
pattern: differing signs at coordinate `i` separate them by the disjoint open sets `{x_i > 0}`
and `{x_i < 0}`, while equal signs allow a continuous straight-line path `t ↦ (1 - t) x + t y`
for `t ∈ [0, 1]` staying inside `(ℝ \ {0})^n`.
-/

namespace OMA.S_mo_510007_Proof

open OMA.S_mo_510007

private noncomputable def sgn {n : ℕ} (x : NonzeroVec n) : Fin n → Bool :=
  fun i => decide (0 < x.1 i)

private lemma sgn_eq_of_mk_eq {n : ℕ} {x y : NonzeroVec n}
    (h : ConnectedComponents.mk x = ConnectedComponents.mk y) : sgn x = sgn y := by
  funext i
  have hmem : y ∈ connectedComponent x :=
    (ConnectedComponents.coe_eq_coe'.mp h.symm)
  have hcont : Continuous (fun z : NonzeroVec n => z.1 i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hpos_open : IsOpen {z : NonzeroVec n | 0 < z.1 i} :=
    isOpen_lt continuous_const hcont
  have hneg_open : IsOpen {z : NonzeroVec n | z.1 i < 0} :=
    isOpen_lt hcont continuous_const
  have hcov : connectedComponent x ⊆
      {z : NonzeroVec n | 0 < z.1 i} ∪ {z : NonzeroVec n | z.1 i < 0} := by
    intro z _
    rcases lt_or_gt_of_ne (z.2 i) with hlt | hgt
    · exact Or.inr hlt
    · exact Or.inl hgt
  have hnotboth : ¬ ((0 < x.1 i ∧ y.1 i < 0) ∨ (x.1 i < 0 ∧ 0 < y.1 i)) := by
    rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · obtain ⟨z, _, hz1, hz2⟩ := isPreconnected_connectedComponent _ _ hpos_open hneg_open hcov
        ⟨x, mem_connectedComponent, hx⟩ ⟨y, hmem, hy⟩
      exact lt_asymm (show 0 < z.1 i from hz1) (show z.1 i < 0 from hz2)
    · obtain ⟨z, _, hz1, hz2⟩ := isPreconnected_connectedComponent _ _ hpos_open hneg_open hcov
        ⟨y, hmem, hy⟩ ⟨x, mem_connectedComponent, hx⟩
      exact lt_asymm (show 0 < z.1 i from hz1) (show z.1 i < 0 from hz2)
  simp only [sgn]
  rcases lt_or_gt_of_ne (x.2 i) with hx | hx <;> rcases lt_or_gt_of_ne (y.2 i) with hy | hy
  · simp [not_lt_of_gt hx, not_lt_of_gt hy]
  · exact absurd (Or.inr ⟨hx, hy⟩) hnotboth
  · exact absurd (Or.inl ⟨hx, hy⟩) hnotboth
  · simp [hx, hy]

private lemma mk_eq_of_sgn_eq {n : ℕ} {x y : NonzeroVec n} (h : sgn x = sgn y) :
    ConnectedComponents.mk x = ConnectedComponents.mk y := by
  have hsame : ∀ i : Fin n, (0 < x.1 i ∧ 0 < y.1 i) ∨ (x.1 i < 0 ∧ y.1 i < 0) := by
    intro i
    have hi := congrFun h i
    simp only [sgn] at hi
    rcases lt_or_gt_of_ne (x.2 i) with hx | hx <;> rcases lt_or_gt_of_ne (y.2 i) with hy | hy
    · exact Or.inr ⟨hx, hy⟩
    · simp [not_lt_of_gt hx, hy] at hi
    · simp [hx, not_lt_of_gt hy] at hi
    · exact Or.inl ⟨hx, hy⟩
  let γ : Set.Icc (0 : ℝ) 1 → NonzeroVec n := fun t =>
    ⟨fun i => (1 - t.1) * x.1 i + t.1 * y.1 i, by
      intro i
      have ht0 : 0 ≤ t.1 := t.2.1
      have ht1 : 0 ≤ 1 - t.1 := sub_nonneg.mpr t.2.2
      rcases hsame i with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have hpos : 0 < (1 - t.1) * x.1 i + t.1 * y.1 i := by
          rcases eq_or_lt_of_le ht0 with ht0' | ht0'
          · rw [← ht0', sub_zero, one_mul, zero_mul, add_zero]; exact hx
          · exact add_pos_of_nonneg_of_pos (mul_nonneg ht1 (le_of_lt hx)) (mul_pos ht0' hy)
        exact ne_of_gt hpos
      · have hneg : (1 - t.1) * x.1 i + t.1 * y.1 i < 0 := by
          rcases eq_or_lt_of_le ht0 with ht0' | ht0'
          · rw [← ht0', sub_zero, one_mul, zero_mul, add_zero]; exact hx
          · exact add_neg_of_nonpos_of_neg
              (mul_nonpos_of_nonneg_of_nonpos ht1 (le_of_lt hx))
              (mul_neg_of_pos_of_neg ht0' hy)
        exact ne_of_lt hneg⟩
  have hγ_cont : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => ?_
    exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1)).isPreconnected
  have hconn : IsPreconnected (Set.range γ) := by
    rw [← Set.image_univ]
    exact isPreconnected_univ.image γ hγ_cont.continuousOn
  have hx_mem : x ∈ Set.range γ := by
    refine ⟨⟨0, le_refl 0, zero_le_one⟩, Subtype.ext (funext fun i => ?_)⟩
    simp [γ]
  have hy_mem : y ∈ Set.range γ := by
    refine ⟨⟨1, zero_le_one, le_refl 1⟩, Subtype.ext (funext fun i => ?_)⟩
    simp [γ]
  have hsub : Set.range γ ⊆ connectedComponent x :=
    hconn.subset_connectedComponent hx_mem
  exact (ConnectedComponents.coe_eq_coe'.mpr (hsub hy_mem)).symm

private noncomputable def sgnLift (n : ℕ) : ConnectedComponents (NonzeroVec n) → (Fin n → Bool) :=
  Quotient.lift sgn fun _ _ h =>
    sgn_eq_of_mk_eq (ConnectedComponents.coe_eq_coe.mpr h)

private noncomputable def compEquiv (n : ℕ) :
    ConnectedComponents (NonzeroVec n) ≃ (Fin n → Bool) := by
  refine Equiv.ofBijective (sgnLift n) ⟨?_, ?_⟩
  · intro c₁ c₂ h
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c₁
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c₂
    exact mk_eq_of_sgn_eq h
  · intro b
    refine ⟨ConnectedComponents.mk ⟨fun i => if b i then 1 else -1, fun i => ?_⟩, ?_⟩
    · dsimp only
      split <;> norm_num
    · funext i
      change sgn ⟨fun j => if b j then 1 else -1, _⟩ i = b i
      simp only [sgn]
      by_cases hbi : b i = true <;> simp [hbi]

end OMA.S_mo_510007_Proof

theorem OMA.solution : type_of% @OMA.S_mo_510007.main := by
  intro n
  refine ⟨⟨OMA.S_mo_510007_Proof.compEquiv n, fun x => ?_⟩, ?_⟩
  · rfl
  · rw [Nat.card_congr (OMA.S_mo_510007_Proof.compEquiv n), Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

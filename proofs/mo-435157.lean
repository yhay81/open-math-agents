import OMAStatements.S_mo_435157
import Mathlib

open TopologicalSpace
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_435157.main := by
  let S : Set (Fin 3 → ℝ) := {v | (∀ i, 0 ≤ v i) ∧ v 0 + v 1 + v 2 ≤ 1}
  have hS_closed : IsClosed S := by
    have hS_eq : S = (⋂ i : Fin 3, {v : Fin 3 → ℝ | 0 ≤ v i}) ∩
        {v : Fin 3 → ℝ | v 0 + v 1 + v 2 ≤ 1} := by
      ext v; simp [S]
    rw [hS_eq]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (((continuous_apply (0 : Fin 3)).add (continuous_apply (1 : Fin 3))).add
        (continuous_apply (2 : Fin 3))) continuous_const)
  have hS_sub_box : S ⊆ Set.pi Set.univ fun _ : Fin 3 => Set.Icc (0 : ℝ) 1 := by
    intro v hv i _
    refine ⟨hv.1 i, ?_⟩
    have h0 := hv.1 0; have h1 := hv.1 1; have h2 := hv.1 2
    fin_cases i <;> dsimp <;> linarith [hv.2]
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hS_closed hS_sub_box
  let m : MetricSpace S := inferInstance
  refine ⟨S, m, ?_, ?_, ?_, ?_⟩
  · -- nice S: coordinatewise infimum p(A)_i = sInf {a_i | a ∈ A}
    let pFun : NonemptyCompacts S → Fin 3 → ℝ :=
      fun A i => sInf ((fun a : S => a.1 i) '' (A : Set S))
    have hp_bdd : ∀ (A : NonemptyCompacts S) (i : Fin 3),
        BddBelow ((fun a : S => a.1 i) '' (A : Set S)) :=
      fun _ i => ⟨0, by rintro _ ⟨a, _, rfl⟩; exact a.2.1 i⟩
    have hp_mem : ∀ A : NonemptyCompacts S, pFun A ∈ S := by
      intro A
      obtain ⟨a₀, ha₀⟩ := A.nonempty
      refine ⟨fun i => le_csInf (A.nonempty.image _) (by rintro _ ⟨a, _, rfl⟩; exact a.2.1 i), ?_⟩
      have hle : ∀ i : Fin 3, pFun A i ≤ a₀.1 i :=
        fun i => csInf_le (hp_bdd A i) ⟨a₀, ha₀, rfl⟩
      linarith [hle 0, hle 1, hle 2, a₀.2.2]
    let p : NonemptyCompacts S → S := fun A => ⟨pFun A, hp_mem A⟩
    have hdist_le : ∀ (A B : NonemptyCompacts S) (i : Fin 3),
        pFun A i - pFun B i ≤ Metric.hausdorffDist (A : Set S) (B : Set S) := by
      intro A B i
      have hfin : Metric.hausdorffEDist (A : Set S) (B : Set S) ≠ ⊤ :=
        Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty B.nonempty
          A.isCompact.isBounded B.isCompact.isBounded
      suffices h : pFun A i - Metric.hausdorffDist (A : Set S) (B : Set S) ≤ pFun B i by linarith
      refine le_csInf (B.nonempty.image _) ?_
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨a, ha, hab⟩ := A.isCompact.exists_infDist_eq_dist A.nonempty b
      have hinf_le : Metric.infDist b (A : Set S) ≤
          Metric.hausdorffDist (A : Set S) (B : Set S) := by
        rw [Metric.hausdorffDist_comm]
        exact Metric.infDist_le_hausdorffDist_of_mem hb (by
          rwa [Metric.hausdorffEDist_comm] at hfin)
      have hcoord : |a.1 i - b.1 i| ≤ dist a b := by
        calc |a.1 i - b.1 i| = dist (a.1 i) (b.1 i) := (Real.dist_eq _ _).symm
          _ ≤ dist a.1 b.1 := dist_le_pi_dist a.1 b.1 i
          _ = dist a b := rfl
      have h1 : pFun A i ≤ a.1 i := csInf_le (hp_bdd A i) ⟨a, ha, rfl⟩
      have h2 : a.1 i - b.1 i ≤ Metric.hausdorffDist (A : Set S) (B : Set S) := by
        calc a.1 i - b.1 i ≤ |a.1 i - b.1 i| := le_abs_self _
          _ ≤ dist a b := hcoord
          _ = dist b a := dist_comm a b
          _ = Metric.infDist b (A : Set S) := hab.symm
          _ ≤ Metric.hausdorffDist (A : Set S) (B : Set S) := hinf_le
      linarith
    refine ⟨p, ?_, ?_⟩
    · refine LipschitzWith.of_dist_le_mul fun A B => ?_
      simp only [NNReal.coe_one, one_mul]
      show dist (p A) (p B) ≤ dist A B
      have hpi : dist (pFun A) (pFun B) ≤ Metric.hausdorffDist (A : Set S) (B : Set S) := by
        rw [dist_pi_le_iff Metric.hausdorffDist_nonneg]
        intro i
        rw [Real.dist_eq, abs_le]
        refine ⟨?_, hdist_le A B i⟩
        have := hdist_le B A i
        rw [Metric.hausdorffDist_comm] at this
        linarith
      exact hpi
    · intro x A hA
      ext i
      simp only [p, pFun, hA, Set.image_singleton, csInf_singleton]
  · exact isCompact_iff_compactSpace.mp hS_compact
  · intro x y
    let γ : Set.Icc (0 : ℝ) 1 → S := fun t =>
      ⟨fun i => (1 - (t : ℝ)) * x.1 i + (t : ℝ) * y.1 i,
        ⟨fun i => add_nonneg (mul_nonneg (by linarith [t.2.2]) (x.2.1 i))
            (mul_nonneg t.2.1 (y.2.1 i)),
         by linarith [mul_le_mul_of_nonneg_left x.2.2 (show 0 ≤ 1 - (t : ℝ) by linarith [t.2.2]),
              mul_le_mul_of_nonneg_left y.2.2 t.2.1]⟩⟩
    refine ⟨γ, ?_, ?_, ?_⟩
    · ext i; simp [γ]
    · ext i; simp [γ]
    · intro s t
      have hcoord : ∀ i : Fin 3,
          dist ((γ s).1 i) ((γ t).1 i) = |(s : ℝ) - (t : ℝ)| * dist (x.1 i) (y.1 i) := by
        intro i
        simp only [γ, Real.dist_eq]
        rw [show (1 - (s : ℝ)) * x.1 i + (s : ℝ) * y.1 i -
              ((1 - (t : ℝ)) * x.1 i + (t : ℝ) * y.1 i) =
              ((s : ℝ) - (t : ℝ)) * (y.1 i - x.1 i) by ring,
          abs_mul, abs_sub_comm (y.1 i)]
      change dist (γ s).1 (γ t).1 = |(s : ℝ) - (t : ℝ)| * dist x.1 y.1
      refine le_antisymm ?_ ?_
      · rw [dist_pi_le_iff (mul_nonneg (abs_nonneg _) dist_nonneg)]
        intro i
        rw [hcoord i]
        exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x.1 y.1 i) (abs_nonneg _)
      · by_cases hst : (s : ℝ) = (t : ℝ)
        · simp [hst]
        · have hpos : 0 < |(s : ℝ) - (t : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hst)
          rw [← le_div_iff₀' hpos]
          rw [dist_pi_le_iff (div_nonneg dist_nonneg hpos.le)]
          intro i
          rw [le_div_iff₀' hpos, ← hcoord i]
          exact dist_le_pi_dist (γ s).1 (γ t).1 i
  · intro hinj
    let e : Fin 3 → Fin 3 → ℝ := fun i j => if j = i then 1 else 0
    have he_mem : ∀ i : Fin 3, e i ∈ S := by
      intro i
      refine ⟨fun j => by simp [e]; split_ifs <;> norm_num, ?_⟩
      fin_cases i <;> simp [e]
    let T : Set (Fin 3 → ℝ) := Set.range e
    let f : T → S := fun a =>
      ⟨a.1, by obtain ⟨i, hi⟩ := a.2; rw [← hi]; exact he_mem i⟩
    have hf_lip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun a b => by
      simp only [NNReal.coe_one, one_mul]; exact le_rfl
    obtain ⟨g, hg_lip, hg_ext⟩ := hinj (Fin 3 → ℝ) T f hf_lip
    let c : Fin 3 → ℝ := fun _ => 1 / 2
    have hge : ∀ i : Fin 3, (1 / 2 : ℝ) ≤ (g c).1 i := by
      intro i
      have hdist_ce : dist c (e i) ≤ 1 / 2 := by
        rw [dist_pi_le_iff (by norm_num)]
        intro j
        simp only [c, e, Real.dist_eq]
        split_ifs <;> norm_num
      have hgc_ge : dist (g c) (g (e i)) ≤ 1 / 2 := by
        calc dist (g c) (g (e i)) ≤ (1 : ℝ≥0) * dist c (e i) := hg_lip.dist_le_mul c (e i)
          _ = dist c (e i) := by simp
          _ ≤ 1 / 2 := hdist_ce
      have heq : g (e i) = ⟨e i, he_mem i⟩ := hg_ext ⟨e i, i, rfl⟩
      rw [heq] at hgc_ge
      have hci : |(g c).1 i - (e i) i| ≤ 1 / 2 := by
        calc |(g c).1 i - (e i) i| = dist ((g c).1 i) ((e i) i) := (Real.dist_eq _ _).symm
          _ ≤ dist (g c).1 (e i) := dist_le_pi_dist _ _ i
          _ = dist (g c) ⟨e i, he_mem i⟩ := rfl
          _ ≤ 1 / 2 := hgc_ge
      simp only [e, ↓reduceIte] at hci
      linarith [(abs_le.mp hci).1]
    linarith [hge 0, hge 1, hge 2, (g c).2.2]

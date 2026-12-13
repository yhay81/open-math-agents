import OMAStatements.S_mo_317039
import Mathlib.Topology.Instances.Real.Lemmas

theorem OMA.solution : type_of% @OMA.S_mo_317039.main := by
  intro X _ _
  rcases isEmpty_or_nonempty X with hE | hNE
  · refine ⟨isEmptyElim, ⟨⟨Subsingleton.elim _ _⟩, isEmptyElim⟩, isClosed_closure.isCompact⟩
  · obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
    let φ : X → (ℕ → Set.Icc (0 : ℝ) 1) :=
      fun x n => ⟨min 1 (dist x (d n)), le_min zero_le_one dist_nonneg, min_le_left _ _⟩
    have hcont : Continuous φ :=
      continuous_pi fun n =>
        Continuous.subtype_mk (continuous_const.min (continuous_id.dist continuous_const)) _
    have hinj : Function.Injective φ := by
      intro x y hxy
      by_contra hne
      have hpos : 0 < dist x y := dist_pos.mpr hne
      let ε : ℝ := min (1 / 2) (dist x y / 2)
      have hε : 0 < ε := lt_min (by norm_num) (half_pos hpos)
      obtain ⟨n, hn⟩ := hd.exists_dist_lt x hε
      have hxn : dist x (d n) < ε := hn
      have hxn1 : dist x (d n) < 1 := lt_of_lt_of_le hxn (le_trans (min_le_left _ _) (by norm_num))
      have hyn : dist x (d n) < dist y (d n) := by
        have htri : dist x y ≤ dist x (d n) + dist (d n) y := dist_triangle x (d n) y
        rw [dist_comm (d n) y] at htri
        have hle : ε ≤ dist x y / 2 := min_le_right _ _
        linarith
      have hlt : min 1 (dist x (d n)) < min 1 (dist y (d n)) := by
        rw [min_eq_right hxn1.le]
        exact lt_min hxn1 hyn
      have heq : min 1 (dist x (d n)) = min 1 (dist y (d n)) :=
        congrArg (fun f => (f n : ℝ)) hxy
      exact hlt.ne heq
    have hind : Topology.IsInducing φ := by
      rw [Topology.isInducing_iff_nhds]
      intro x
      refine le_antisymm hcont.continuousAt.tendsto.le_comap ?_
      intro U hU
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
      let r' : ℝ := min 1 r
      have hr' : 0 < r' := lt_min one_pos hr
      obtain ⟨n, hn⟩ := hd.exists_dist_lt x (by linarith : 0 < r' / 3)
      let V : Set (ℕ → Set.Icc (0 : ℝ) 1) := {z | (z n : ℝ) < r' / 2}
      have hVopen : IsOpen V :=
        isOpen_lt (continuous_subtype_val.comp (continuous_apply n)) continuous_const
      have hVx : φ x ∈ V := by
        show min 1 (dist x (d n)) < r' / 2
        have h1 : dist x (d n) < r' / 3 := hn
        exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
      refine Filter.mem_comap.mpr ⟨V, hVopen.mem_nhds hVx, ?_⟩
      intro y hy
      apply hball
      rw [Metric.mem_ball]
      have hy' : min 1 (dist y (d n)) < r' / 2 := hy
      have hr'2 : r' / 2 < 1 := by
        have : r' ≤ 1 := min_le_left _ _
        linarith
      have hyn : dist y (d n) < r' / 2 := by
        rcases le_or_gt 1 (dist y (d n)) with hge | hlt
        · rw [min_eq_left hge] at hy'
          linarith
        · rwa [min_eq_right hlt.le] at hy'
      have htri : dist y x ≤ dist y (d n) + dist (d n) x := dist_triangle y (d n) x
      rw [dist_comm (d n) x] at htri
      have hr'r : r' ≤ r := min_le_right _ _
      linarith
    exact ⟨φ, ⟨hind, hinj⟩, isClosed_closure.isCompact⟩

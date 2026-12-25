import OMAStatements.S_arxiv_2303_05723
import Mathlib

open Classical in
private theorem split_three_admissible :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.Connected →
      (∃ K : Set V, G.IsClique K ∧ ∀ x ∈ Kᶜ, ∀ y ∈ Kᶜ, ¬ G.Adj x y) →
      ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ x y : V, G.Adj x y → T.dist x y ≤ 3 := by
  intro V _ G hconn ⟨K, hclique, hindep⟩
  by_cases hK : K.Nonempty
  · obtain ⟨r, hrK⟩ := hK
    have hnbr : ∀ x, x ∈ Kᶜ → ∃ y ∈ K, G.Adj x y := by
      intro x hx
      obtain ⟨p⟩ := hconn.preconnected x r
      cases p with
      | nil => exact (hx hrK).elim
      | @cons _ w _ hadj _ =>
        have hwK : w ∈ K := by
          by_contra hw
          exact hindep x hx w hw hadj
        exact ⟨w, hwK, hadj⟩
    let p : V → V := fun x =>
      if hx : x ∈ Kᶜ then (hnbr x hx).choose else r
    have hpK : ∀ x, p x ∈ K := by
      intro x
      dsimp only [p]
      split_ifs with hx
      · exact (hnbr x hx).choose_spec.1
      · exact hrK
    have hp_of_mem : ∀ v, v ∈ K → p v = r := by
      intro v hv
      have hnc : v ∉ Kᶜ := Set.notMem_compl_iff.mpr hv
      exact dif_neg hnc
    have hpadj : ∀ x, x ∈ Kᶜ → G.Adj x (p x) := by
      intro x hx
      dsimp only [p]
      rw [dif_pos hx]
      exact (hnbr x hx).choose_spec.2
    let T : SimpleGraph V :=
      { Adj := fun u v => u ≠ v ∧ (u = p v ∨ v = p u)
        symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
    have hle : T ≤ G := by
      intro u v ⟨hne, h⟩
      rcases h with rfl | rfl
      · by_cases hv : v ∈ Kᶜ
        · exact (hpadj v hv).symm
        · have hvK : v ∈ K := Set.notMem_compl_iff.mp hv
          rw [hp_of_mem v hvK] at hne ⊢
          exact hclique hrK hvK hne
      · by_cases hu : u ∈ Kᶜ
        · exact hpadj u hu
        · have huK : u ∈ K := Set.notMem_compl_iff.mp hu
          rw [hp_of_mem u huK] at hne ⊢
          exact hclique huK hrK hne
    have hdist_r : ∀ v : V, T.Reachable v r ∧ T.dist v r ≤ 2 := by
      intro v
      by_cases hv : v = r
      · subst hv
        exact ⟨SimpleGraph.Reachable.refl v, by simp⟩
      · by_cases hvK : v ∈ K
        · have hadj : T.Adj v r := ⟨hv, Or.inr (hp_of_mem v hvK).symm⟩
          exact ⟨hadj.reachable, (SimpleGraph.dist_le hadj.toWalk).trans (by simp)⟩
        · have hvc : v ∈ Kᶜ := hvK
          have hne1 : v ≠ p v := fun h => hvc (h ▸ hpK v)
          have hadj1 : T.Adj v (p v) := ⟨hne1, Or.inr rfl⟩
          by_cases hpr : p v = r
          · rw [hpr] at hadj1
            exact ⟨hadj1.reachable, (SimpleGraph.dist_le hadj1.toWalk).trans (by simp)⟩
          · have hadj2 : T.Adj (p v) r := ⟨hpr, Or.inr (hp_of_mem (p v) (hpK v)).symm⟩
            let w : T.Walk v r := SimpleGraph.Walk.cons hadj1 hadj2.toWalk
            exact ⟨⟨w⟩, (SimpleGraph.dist_le w).trans (by simp [w])⟩
    have hdist_K : ∀ v : V, v ∈ K → T.dist v r ≤ 1 := by
      intro v hvK
      by_cases hv : v = r
      · subst hv; simp
      · have hadj : T.Adj v r := ⟨hv, Or.inr (hp_of_mem v hvK).symm⟩
        exact (SimpleGraph.dist_le hadj.toWalk).trans (by simp)
    have hTconn : T.Connected := by
      let _ : Nonempty V := ⟨r⟩
      exact ⟨fun u v => (hdist_r u).1.trans (hdist_r v).1.symm⟩
    let depth : V → ℕ := fun v =>
      if v = r then 0 else if v ∈ K then 1 else 2
    have hdepth_p : ∀ v : V, v ≠ r → depth (p v) < depth v := by
      intro v hv
      by_cases hvK : v ∈ K
      · have hpv := hp_of_mem v hvK
        simp [depth, hpv, hv, hvK]
      · have hpp := hpK v
        by_cases hpr : p v = r
        · simp [depth, hpr, hv, hvK]
        · simp [depth, hpr, hpp, hv, hvK]
    have hTacyc : T.IsAcyclic := by
      intro u c hc
      have hlen : 3 ≤ c.length := hc.three_le_length
      have hpos : 0 < c.length := by omega
      obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.range c.length)
        (fun j => depth (c.getVert j)) ⟨0, Finset.mem_range.mpr hpos⟩
      have hi_lt : i < c.length := Finset.mem_range.mp hi
      let u0 := c.getVert i
      let j_prev := if i = 0 then c.length - 1 else i - 1
      let j_next := if i + 1 = c.length then 0 else i + 1
      have hjp_lt : j_prev < c.length := by dsimp only [j_prev]; split_ifs <;> omega
      have hjn_lt : j_next < c.length := by dsimp only [j_next]; split_ifs <;> omega
      have hjp_ne_jn : j_prev ≠ j_next := by dsimp only [j_prev, j_next]; split_ifs <;> omega
      have hadj_prev : T.Adj (c.getVert j_prev) u0 := by
        dsimp only [j_prev, u0]
        split_ifs with h0
        · subst h0
          have h := c.adj_getVert_succ (i := c.length - 1) (by omega)
          have h1 : c.length - 1 + 1 = c.length := by omega
          rw [h1, SimpleGraph.Walk.getVert_length] at h
          rw [SimpleGraph.Walk.getVert_zero]
          exact h
        · have h := c.adj_getVert_succ (i := i - 1) (by omega)
          have h1 : i - 1 + 1 = i := by omega
          rw [h1] at h
          exact h
      have hadj_next : T.Adj u0 (c.getVert j_next) := by
        dsimp only [j_next, u0]
        split_ifs with hl
        · have h := c.adj_getVert_succ hi_lt
          rw [hl, SimpleGraph.Walk.getVert_length] at h
          rw [SimpleGraph.Walk.getVert_zero]
          exact h
        · exact c.adj_getVert_succ hi_lt
      have hle_prev : depth (c.getVert j_prev) ≤ depth u0 :=
        hmax j_prev (Finset.mem_range.mpr hjp_lt)
      have hle_next : depth (c.getVert j_next) ≤ depth u0 :=
        hmax j_next (Finset.mem_range.mpr hjn_lt)
      have h_eq_p : ∀ v : V, T.Adj u0 v → depth v ≤ depth u0 → v = p u0 := by
        intro v ⟨hne, h⟩ hdv
        rcases h with hpv | hvpu
        · have hvr : v ≠ r := by
            intro hr
            rw [hr, hp_of_mem r hrK] at hpv
            exact hne (hpv.trans hr.symm)
          have := hdepth_p v hvr
          rw [← hpv] at this
          omega
        · exact hvpu
      have hp1 : c.getVert j_prev = p u0 := h_eq_p _ hadj_prev.symm hle_prev
      have hp2 : c.getVert j_next = p u0 := h_eq_p _ hadj_next hle_next
      have hv_eq : c.getVert j_prev = c.getVert j_next := hp1.trans hp2.symm
      have hnd : c.support.tail.Nodup := hc.support_nodup
      have hlen_tail : c.support.tail.length = c.length := by
        simp [SimpleGraph.Walk.length_support]
      have hmap : ∀ j (hj : j < c.length),
          c.support.tail[if j = 0 then c.length - 1 else j - 1]'(by rw [hlen_tail]; split_ifs <;> omega) = c.getVert j := by
        intro j hj
        by_cases hj0 : j = 0
        · subst hj0
          simp only [↓reduceIte, List.getElem_tail]
          have h1 : c.length - 1 + 1 = c.length := by omega
          simp only [h1]
          rw [← c.getVert_eq_support_getElem le_rfl, SimpleGraph.Walk.getVert_length,
            SimpleGraph.Walk.getVert_zero]
        · simp only [if_neg hj0, List.getElem_tail]
          have h1 : j - 1 + 1 = j := by omega
          simp only [h1]
          rw [← c.getVert_eq_support_getElem hj.le]
      let k1 := if j_prev = 0 then c.length - 1 else j_prev - 1
      let k2 := if j_next = 0 then c.length - 1 else j_next - 1
      have hk1 : k1 < c.support.tail.length := by dsimp only [k1]; rw [hlen_tail]; split_ifs <;> omega
      have hk2 : k2 < c.support.tail.length := by dsimp only [k2]; rw [hlen_tail]; split_ifs <;> omega
      have hkeq : c.support.tail[k1]'hk1 = c.support.tail[k2]'hk2 :=
        (hmap j_prev hjp_lt).trans (hv_eq.trans (hmap j_next hjn_lt).symm)
      have hk12 : k1 = k2 :=
        congrArg Fin.val ((List.nodup_iff_injective_get.mp hnd) hkeq)
      have hj_eq : j_prev = j_next := by
        dsimp only [k1, k2] at hk12
        split_ifs at hk12 <;> omega
      exact hjp_ne_jn hj_eq
    have htri : ∀ x y : V, T.dist x y ≤ T.dist x r + T.dist y r := by
      intro x y
      obtain ⟨w1, hw1⟩ := (hdist_r x).1.exists_walk_length_eq_dist
      obtain ⟨w2, hw2⟩ := (hdist_r y).1.exists_walk_length_eq_dist
      exact (SimpleGraph.dist_le (w1.append w2.reverse)).trans (by simp [hw1, hw2])
    refine ⟨T, hle, ⟨hTconn, hTacyc⟩, ?_⟩
    intro x y hadj
    by_cases hxK : x ∈ K
    · by_cases hyK : y ∈ K
      · calc T.dist x y ≤ T.dist x r + T.dist y r := htri x y
          _ ≤ 1 + 1 := Nat.add_le_add (hdist_K x hxK) (hdist_K y hyK)
          _ ≤ 3 := by omega
      · calc T.dist x y ≤ T.dist x r + T.dist y r := htri x y
          _ ≤ 1 + 2 := Nat.add_le_add (hdist_K x hxK) (hdist_r y).2
          _ = 3 := rfl
    · by_cases hyK : y ∈ K
      · calc T.dist x y ≤ T.dist x r + T.dist y r := htri x y
          _ ≤ 2 + 1 := Nat.add_le_add (hdist_r x).2 (hdist_K y hyK)
          _ = 3 := rfl
      · exact (hindep x hxK y hyK hadj).elim
  · have hK_empty : ∀ v : V, v ∈ Kᶜ := fun v hv => hK ⟨v, hv⟩
    have hno_adj : ∀ u v : V, ¬ G.Adj u v := fun u v => hindep u (hK_empty u) v (hK_empty v)
    have hacyc : G.IsAcyclic := by
      intro u c hc
      cases c with
      | nil => exact hc.ne_nil rfl
      | cons hadj _ => exact hno_adj _ _ hadj
    exact ⟨G, le_rfl, ⟨hconn, hacyc⟩, fun x y hadj => (hno_adj x y hadj).elim⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_05723.main := by
  exact split_three_admissible

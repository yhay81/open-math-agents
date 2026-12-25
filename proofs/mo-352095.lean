import OMAStatements.S_mo_352095
import Mathlib

open OMA.S_mo_352095

/-- General axis-parallel labelled rectangle count: `2 * n^2 * (n - 1)^2 = 8 * (n.choose 2)^2`. -/
private lemma labelled_axis (n : ℕ) : labelled n axisSide = 8 * (n.choose 2) ^ 2 := by
  let S := (((Finset.range n ×ˢ Finset.range n) ×ˢ (Finset.range n ×ˢ Finset.range n)) ×ˢ
    ((Finset.range n ×ˢ Finset.range n) ×ˢ (Finset.range n ×ˢ Finset.range n))).filter
      fun t => isRect t.1.1 t.1.2 t.2.1 t.2.2 && axisSide t.1.1 t.1.2
  let T : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    ((Finset.range n ×ˢ Finset.range n).filter (fun a => a.1 ≠ a.2)) ×ˢ
    ((Finset.range n ×ˢ Finset.range n).filter (fun b => b.1 ≠ b.2))
  let S_h := S.filter (fun t => t.1.1.2 = t.1.2.2)
  let S_v := S.filter (fun t => t.1.1.1 = t.1.2.1)
  have hunion : S_h ∪ S_v = S := by
    ext t
    simp only [S_h, S_v, S, Finset.mem_union, Finset.mem_filter, Bool.and_eq_true, axisSide,
      Bool.or_eq_true, beq_iff_eq]
    tauto
  have hdisj : Disjoint S_h S_v := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [S_h, S_v, S, Finset.mem_filter, Bool.and_eq_true, isRect, bne_iff_ne] at h1 h2
    have hneq : t.1.1 ≠ t.1.2 := by tauto
    exact hneq (Prod.ext h2.2 h1.2)
  have hcard_T : T.card = (n * (n - 1)) ^ 2 := by
    have h1 : ((Finset.range n ×ˢ Finset.range n).filter (fun a => a.1 ≠ a.2)).card =
        n * (n - 1) := by
      have hpart : (Finset.range n ×ˢ Finset.range n).filter (fun a => a.1 ≠ a.2) ∪
          (Finset.range n).image (fun i => (i, i)) = Finset.range n ×ˢ Finset.range n := by
        ext ⟨a, b⟩
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro (⟨h, _⟩ | ⟨i, hi, rfl, rfl⟩) <;> exact ⟨by omega, by omega⟩
        · intro ⟨ha, hb⟩
          by_cases hab : a = b
          · exact Or.inr ⟨a, ha, rfl, hab⟩
          · exact Or.inl ⟨⟨ha, hb⟩, hab⟩
      have hdj : Disjoint ((Finset.range n ×ˢ Finset.range n).filter (fun a => a.1 ≠ a.2))
          ((Finset.range n).image (fun i => (i, i))) := by
        rw [Finset.disjoint_left]
        intro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_filter, Finset.mem_image, Prod.mk.injEq] at h1 h2
        rcases h2 with ⟨i, _, rfl, rfl⟩
        exact h1.2 rfl
      have hc := Finset.card_union_of_disjoint hdj
      rw [hpart, Finset.card_product, Finset.card_range,
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_range] at hc
      have : n * n = n + n * (n - 1) := by
        cases n with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel]; ring
      omega
    rw [Finset.card_product, h1, sq]
  have hcard_Sh : S_h.card = T.card := by
    refine Finset.card_bij (fun t _ => ((t.1.1.1, t.1.2.1), (t.1.1.2, t.2.2.2))) ?_ ?_ ?_
    · intro ⟨⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩, ⟨⟨x3, y3⟩, ⟨x4, y4⟩⟩⟩ ht
      simp only [S_h, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Bool.and_eq_true, isRect, axisSide, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at ht
      rcases ht with ⟨⟨⟨⟨⟨hx1, hy1⟩, ⟨hx2, hy2⟩⟩, ⟨⟨hx3, hy3⟩, ⟨hx4, hy4⟩⟩⟩, hrect, _⟩, hy12⟩
      simp only [T, Finset.mem_product, Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨⟨hx1, hx2⟩, ?_⟩, ⟨⟨hy1, hy4⟩, ?_⟩⟩
      · intro hxx; apply (show (x1, y1) ≠ (x2, y2) by tauto); exact Prod.ext hxx hy12
      · intro hyy
        have hsum1 : x1 + x3 = x2 + x4 := by tauto
        have hsum2 : y1 + y3 = y2 + y4 := by tauto
        have hdiag : ((x1 : ℤ) - x3) ^ 2 + ((y1 : ℤ) - y3) ^ 2 =
            ((x2 : ℤ) - x4) ^ 2 + ((y2 : ℤ) - y4) ^ 2 := by tauto
        have hy34 : y3 = y4 := by omega
        have hx14 : x1 = x4 := by
          have hs1 : (x1 : ℤ) + x3 = x2 + x4 := by exact_mod_cast hsum1
          have hsq : ((x1 : ℤ) - x3) ^ 2 = ((x2 : ℤ) - x4) ^ 2 := by
            rw [hy34, hy12] at hdiag
            linarith
          have hfac : ((x1 : ℤ) - x3 - ((x2 : ℤ) - x4)) * ((x1 : ℤ) - x3 + ((x2 : ℤ) - x4)) = 0 := by
            linarith
          rcases mul_eq_zero.mp hfac with hf | hf
          · have hx12 : x1 = x2 := by omega
            exact absurd (Prod.ext hx12 hy12) (show (x1, y1) ≠ (x2, y2) by tauto)
          · omega
        exact (show (x4, y4) ≠ (x1, y1) by tauto) (Prod.ext hx14.symm hyy.symm)
    · intro ⟨⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩, ⟨⟨x3, y3⟩, ⟨x4, y4⟩⟩⟩ h1
        ⟨⟨⟨x1', y1'⟩, ⟨x2', y2'⟩⟩, ⟨⟨x3', y3'⟩, ⟨x4', y4'⟩⟩⟩ h2 heq
      simp only [Prod.mk.injEq] at heq
      have recon : ∀ {a1 b1 a2 b2 a3 b3 a4 b4 : ℕ},
          (((a1, b1), (a2, b2)), ((a3, b3), (a4, b4))) ∈ S_h →
          b2 = b1 ∧ a4 = a1 ∧ a3 = a2 ∧ b3 = b4 := by
        intro a1 b1 a2 b2 a3 b3 a4 b4 h
        simp only [S_h, S, Finset.mem_filter, Bool.and_eq_true, isRect, beq_iff_eq, bne_iff_ne] at h
        have hsum1 : a1 + a3 = a2 + a4 := by tauto
        have hsum2 : b1 + b3 = b2 + b4 := by tauto
        have hdiag : ((a1 : ℤ) - a3) ^ 2 + ((b1 : ℤ) - b3) ^ 2 =
            ((a2 : ℤ) - a4) ^ 2 + ((b2 : ℤ) - b4) ^ 2 := by tauto
        have hb12 : b1 = b2 := h.2
        have hb34 : b3 = b4 := by omega
        have hneq12 : (a1, b1) ≠ (a2, b2) := by tauto
        have ha12 : a1 ≠ a2 := fun ha => hneq12 (Prod.ext ha hb12)
        have ha14 : a4 = a1 := by
          have hs1 : (a1 : ℤ) + a3 = a2 + a4 := by exact_mod_cast hsum1
          have hb12z : (b1 : ℤ) = b2 := by exact_mod_cast hb12
          have hb34z : (b3 : ℤ) = b4 := by exact_mod_cast hb34
          have hfac : ((a1 : ℤ) - a4) * ((a1 : ℤ) - a2) = 0 := by
            have : (a3 : ℤ) = a2 + a4 - a1 := by omega
            nlinarith
          have hsub : (a1 : ℤ) - a4 = 0 := (mul_eq_zero.mp hfac).resolve_right (by omega)
          omega
        exact ⟨hb12.symm, ha14, by omega, hb34⟩
      obtain ⟨e1, e2, e3, e4⟩ := recon h1
      obtain ⟨e1', e2', e3', e4'⟩ := recon h2
      rcases heq with ⟨⟨hx1, hx2⟩, ⟨hy1, hy4⟩⟩
      simp only [Prod.mk.injEq]
      refine ⟨⟨⟨hx1, hy1⟩, ⟨hx2, by omega⟩⟩, ⟨⟨by omega, by omega⟩, ⟨by omega, hy4⟩⟩⟩
    · intro ⟨⟨x1, x2⟩, ⟨y1, y4⟩⟩ hT
      simp only [T, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hT
      rcases hT with ⟨⟨⟨hx1, hx2⟩, hxne⟩, ⟨⟨hy1, hy4⟩, hyne⟩⟩
      refine ⟨(((x1, y1), (x2, y1)), ((x2, y4), (x1, y4))), ?_, rfl⟩
      simp only [S_h, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Bool.and_eq_true, isRect, axisSide, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
      refine ⟨⟨⟨⟨⟨hx1, hy1⟩, ⟨hx2, hy1⟩⟩, ⟨⟨hx2, hy4⟩, ⟨hx1, hy4⟩⟩⟩, ?_, ?_⟩, trivial⟩
      · refine ⟨⟨⟨⟨⟨⟨⟨⟨Nat.add_comm x1 x2, trivial⟩, by ring⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        all_goals intro h; simp only [Prod.mk.injEq] at h; omega
      · exact Or.inr trivial
  have hcard_Sv : S_v.card = S_h.card := by
    refine Finset.card_bij (fun t _ =>
      (((t.1.1.2, t.1.1.1), (t.1.2.2, t.1.2.1)), ((t.2.1.2, t.2.1.1), (t.2.2.2, t.2.2.1)))) ?_ ?_ ?_
    · intro ⟨⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩, ⟨⟨x3, y3⟩, ⟨x4, y4⟩⟩⟩ h
      simp only [S_v, S_h, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Bool.and_eq_true, isRect, axisSide, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h ⊢
      rcases h with ⟨⟨⟨⟨⟨hx1, hy1⟩, ⟨hx2, hy2⟩⟩, ⟨⟨hx3, hy3⟩, ⟨hx4, hy4⟩⟩⟩, hr, _⟩, hx12⟩
      rcases hr with ⟨⟨⟨⟨⟨⟨⟨⟨hs1, hs2⟩, hd⟩, h12⟩, h23⟩, h34⟩, h41⟩, h13⟩, h24⟩
      refine ⟨⟨⟨⟨⟨hy1, hx1⟩, ⟨hy2, hx2⟩⟩, ⟨⟨hy3, hx3⟩, ⟨hy4, hx4⟩⟩⟩, ?_, Or.inr hx12⟩, hx12⟩
      refine ⟨⟨⟨⟨⟨⟨⟨⟨hs2, hs1⟩, by linarith⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      all_goals intro heq; simp only [Prod.mk.injEq] at heq
      · exact h12 (Prod.ext heq.2 heq.1)
      · exact h23 (Prod.ext heq.2 heq.1)
      · exact h34 (Prod.ext heq.2 heq.1)
      · exact h41 (Prod.ext heq.2 heq.1)
      · exact h13 (Prod.ext heq.2 heq.1)
      · exact h24 (Prod.ext heq.2 heq.1)
    · intro ⟨⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩, ⟨⟨x3, y3⟩, ⟨x4, y4⟩⟩⟩ _
        ⟨⟨⟨x1', y1'⟩, ⟨x2', y2'⟩⟩, ⟨⟨x3', y3'⟩, ⟨x4', y4'⟩⟩⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩, ⟨⟨a3, b3⟩, ⟨a4, b4⟩⟩⟩
      subst a1 b1 a2 b2 a3 b3 a4 b4; rfl
    · intro ⟨⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩, ⟨⟨x3, y3⟩, ⟨x4, y4⟩⟩⟩ h
      refine ⟨(((y1, x1), (y2, x2)), ((y3, x3), (y4, x4))), ?_, rfl⟩
      simp only [S_v, S_h, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Bool.and_eq_true, isRect, axisSide, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h ⊢
      rcases h with ⟨⟨⟨⟨⟨hx1, hy1⟩, ⟨hx2, hy2⟩⟩, ⟨⟨hx3, hy3⟩, ⟨hx4, hy4⟩⟩⟩, hr, _⟩, hy12⟩
      rcases hr with ⟨⟨⟨⟨⟨⟨⟨⟨hs1, hs2⟩, hd⟩, h12⟩, h23⟩, h34⟩, h41⟩, h13⟩, h24⟩
      refine ⟨⟨⟨⟨⟨hy1, hx1⟩, ⟨hy2, hx2⟩⟩, ⟨⟨hy3, hx3⟩, ⟨hy4, hx4⟩⟩⟩, ?_, Or.inl hy12⟩, hy12⟩
      refine ⟨⟨⟨⟨⟨⟨⟨⟨hs2, hs1⟩, by linarith⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      all_goals intro heq; simp only [Prod.mk.injEq] at heq
      · exact h12 (Prod.ext heq.2 heq.1)
      · exact h23 (Prod.ext heq.2 heq.1)
      · exact h34 (Prod.ext heq.2 heq.1)
      · exact h41 (Prod.ext heq.2 heq.1)
      · exact h13 (Prod.ext heq.2 heq.1)
      · exact h24 (Prod.ext heq.2 heq.1)
  have hS_card : labelled n axisSide = 2 * (n * (n - 1)) ^ 2 := by
    change S.card = _
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_Sv, hcard_Sh, hcard_T]
    ring
  rw [hS_card]
  have hch : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  calc 2 * (n * (n - 1)) ^ 2 = 2 * (2 * n.choose 2) ^ 2 := by rw [hch]
  _ = 8 * (n.choose 2) ^ 2 := by ring

/-- Fast parameterization of slope-1 labelled rectangles `(p, p + u, p + u + v, p + v)`. -/
private def diagParam (n : ℕ) : Finset ((ℕ × ℕ) × Bool × ℤ × ℤ) :=
  ((Finset.range n ×ˢ Finset.range n) ×ˢ
    ((Finset.univ : Finset Bool) ×ˢ
      (((Finset.range (2 * n + 1)).image (fun k : ℕ => (k : ℤ) - n)) ×ˢ
       ((Finset.range (2 * n + 1)).image (fun k : ℕ => (k : ℤ) - n))))).filter fun c =>
    let (p, b, t1, t2) := c
    let ux : ℤ := t1
    let uy : ℤ := if b then t1 else -t1
    let vx : ℤ := t2
    let vy : ℤ := if b then -t2 else t2
    t1 != 0 && t2 != 0 &&
    0 ≤ (p.1 : ℤ) + ux && (p.1 : ℤ) + ux < n &&
    0 ≤ (p.2 : ℤ) + uy && (p.2 : ℤ) + uy < n &&
    0 ≤ (p.1 : ℤ) + vx && (p.1 : ℤ) + vx < n &&
    0 ≤ (p.2 : ℤ) + vy && (p.2 : ℤ) + vy < n &&
    0 ≤ (p.1 : ℤ) + ux + vx && (p.1 : ℤ) + ux + vx < n &&
    0 ≤ (p.2 : ℤ) + uy + vy && (p.2 : ℤ) + uy + vy < n

set_option maxHeartbeats 800000 in
private lemma diag_card_eq (n : ℕ) : labelled n diagSide = (diagParam n).card := by
  symm
  refine Finset.card_bij
    (fun c _ =>
      let (p, b, t1, t2) := c
      let uy : ℤ := if b then t1 else -t1
      let vy : ℤ := if b then -t2 else t2
      (((p.1, p.2), (((p.1 : ℤ) + t1).toNat, ((p.2 : ℤ) + uy).toNat)),
       ((((p.1 : ℤ) + t1 + t2).toNat, ((p.2 : ℤ) + uy + vy).toNat),
        (((p.1 : ℤ) + t2).toNat, ((p.2 : ℤ) + vy).toNat))))
    ?_ ?_ ?_
  · intro ⟨⟨x, y⟩, b, t1, t2⟩ hc
    simp only [diagParam, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_image, Finset.mem_univ, true_and, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨hx, hy⟩, _, _⟩, h⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Bool.and_eq_true, isRect, diagSide, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, hx1l⟩, hx1u⟩, hy1l⟩, hy1u⟩, hx2l⟩, hx2u⟩, hy2l⟩, hy2u⟩, hx3l⟩, hx3u⟩, hy3l⟩, hy3u⟩
      have hx1 : 0 ≤ (x : ℤ) + t1 ∧ (x : ℤ) + t1 < n := ⟨hx1l, hx1u⟩
      have hy1 : 0 ≤ (y : ℤ) + -t1 ∧ (y : ℤ) + -t1 < n := ⟨hy1l, hy1u⟩
      have hx2 : 0 ≤ (x : ℤ) + t2 ∧ (x : ℤ) + t2 < n := ⟨hx2l, hx2u⟩
      have hy2 : 0 ≤ (y : ℤ) + t2 ∧ (y : ℤ) + t2 < n := ⟨hy2l, hy2u⟩
      have hx3 : 0 ≤ (x : ℤ) + t1 + t2 ∧ (x : ℤ) + t1 + t2 < n := ⟨hx3l, hx3u⟩
      have hy3 : 0 ≤ (y : ℤ) + -t1 + t2 ∧ (y : ℤ) + -t1 + t2 < n := ⟨hy3l, hy3u⟩
      have e1 : (((x : ℤ) + t1).toNat : ℤ) = x + t1 := Int.toNat_of_nonneg hx1.1
      have e2 : (((y : ℤ) + -t1).toNat : ℤ) = y - t1 := by omega
      have e3 : (((x : ℤ) + t2).toNat : ℤ) = x + t2 := Int.toNat_of_nonneg hx2.1
      have e4 : (((y : ℤ) + t2).toNat : ℤ) = y + t2 := Int.toNat_of_nonneg hy2.1
      have e5 : (((x : ℤ) + t1 + t2).toNat : ℤ) = x + t1 + t2 := Int.toNat_of_nonneg hx3.1
      have e6 : (((y : ℤ) + -t1 + t2).toNat : ℤ) = y - t1 + t2 := by omega
      refine ⟨⟨⟨⟨hx, hy⟩, ⟨by omega, by omega⟩⟩, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩, ?_, ?_⟩
      · refine ⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · rw [e1, e2, e3, e4, e5, e6]; ring
        all_goals intro heq; simp only [Prod.mk.injEq] at heq; omega
      · exact Or.inr (by omega)
    · simp only [↓reduceIte] at h ⊢
      rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, hx1l⟩, hx1u⟩, hy1l⟩, hy1u⟩, hx2l⟩, hx2u⟩, hy2l⟩, hy2u⟩, hx3l⟩, hx3u⟩, hy3l⟩, hy3u⟩
      have hx1 : 0 ≤ (x : ℤ) + t1 ∧ (x : ℤ) + t1 < n := ⟨hx1l, hx1u⟩
      have hy1 : 0 ≤ (y : ℤ) + t1 ∧ (y : ℤ) + t1 < n := ⟨hy1l, hy1u⟩
      have hx2 : 0 ≤ (x : ℤ) + t2 ∧ (x : ℤ) + t2 < n := ⟨hx2l, hx2u⟩
      have hy2 : 0 ≤ (y : ℤ) + -t2 ∧ (y : ℤ) + -t2 < n := ⟨hy2l, hy2u⟩
      have hx3 : 0 ≤ (x : ℤ) + t1 + t2 ∧ (x : ℤ) + t1 + t2 < n := ⟨hx3l, hx3u⟩
      have hy3 : 0 ≤ (y : ℤ) + t1 + -t2 ∧ (y : ℤ) + t1 + -t2 < n := ⟨hy3l, hy3u⟩
      have e1 : (((x : ℤ) + t1).toNat : ℤ) = x + t1 := Int.toNat_of_nonneg hx1.1
      have e2 : (((y : ℤ) + t1).toNat : ℤ) = y + t1 := Int.toNat_of_nonneg hy1.1
      have e3 : (((x : ℤ) + t2).toNat : ℤ) = x + t2 := Int.toNat_of_nonneg hx2.1
      have e4 : (((y : ℤ) + -t2).toNat : ℤ) = y - t2 := by omega
      have e5 : (((x : ℤ) + t1 + t2).toNat : ℤ) = x + t1 + t2 := Int.toNat_of_nonneg hx3.1
      have e6 : (((y : ℤ) + t1 + -t2).toNat : ℤ) = y + t1 - t2 := by omega
      refine ⟨⟨⟨⟨hx, hy⟩, ⟨by omega, by omega⟩⟩, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩, ?_, ?_⟩
      · refine ⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · rw [e1, e2, e3, e4, e5, e6]; ring
        all_goals intro heq; simp only [Prod.mk.injEq] at heq; omega
      · exact Or.inl (by omega)
  · intro ⟨⟨x, y⟩, b, t1, t2⟩ h1 ⟨⟨x', y'⟩, b', t1', t2'⟩ h2 heq
    simp only [diagParam, Finset.mem_filter, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at h1 h2
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨⟨⟨hx, hy⟩, ⟨hqx, hqy⟩⟩, ⟨_, ⟨hsx, hsy⟩⟩⟩
    subst hx; subst hy
    cases b <;> cases b' <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 h2 hqx hqy hsx hsy
    · have ht1 : t1 = t1' := by omega
      have ht2 : t2 = t2' := by omega
      subst ht1; subst ht2; rfl
    · exfalso; omega
    · exfalso; omega
    · have ht1 : t1 = t1' := by omega
      have ht2 : t2 = t2' := by omega
      subst ht1; subst ht2; rfl
  · intro ⟨⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩, ⟨⟨x3, y3⟩, ⟨x4, y4⟩⟩⟩ hrect
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Bool.and_eq_true, isRect, diagSide, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hrect
    rcases hrect with ⟨⟨⟨⟨hx1, hy1⟩, ⟨hx2, hy2⟩⟩, ⟨⟨hx3, hy3⟩, ⟨hx4, hy4⟩⟩⟩, hr, hd⟩
    have hsum1 : x1 + x3 = x2 + x4 := by tauto
    have hsum2 : y1 + y3 = y2 + y4 := by tauto
    have hdiag : ((x1 : ℤ) - x3) ^ 2 + ((y1 : ℤ) - y3) ^ 2 =
        ((x2 : ℤ) - x4) ^ 2 + ((y2 : ℤ) - y4) ^ 2 := by tauto
    have hdot : ((x2 : ℤ) - x1) * ((x4 : ℤ) - x1) + ((y2 : ℤ) - y1) * ((y4 : ℤ) - y1) = 0 := by
      have hx3e : (x3 : ℤ) = x2 + x4 - x1 := by omega
      have hy3e : (y3 : ℤ) = y2 + y4 - y1 := by omega
      rw [hx3e, hy3e] at hdiag
      nlinarith
    have hneq12 : (x1, y1) ≠ (x2, y2) := by tauto
    have hneq41 : (x4, y4) ≠ (x1, y1) := by tauto
    let t1 : ℤ := (x2 : ℤ) - x1
    let t2 : ℤ := (x4 : ℤ) - x1
    rcases hd with hpos | hneg
    · have ht1_ne : t1 ≠ 0 := by
        intro h; apply hneq12; exact Prod.ext (by omega) (by omega)
      have hvy : (y4 : ℤ) - y1 = -t2 := by
        have hfac : t1 * ((y4 : ℤ) - y1 + t2) = 0 := by
          have hy21 : (y2 : ℤ) - y1 = t1 := by omega
          have : t1 * t2 + t1 * ((y4 : ℤ) - y1) = 0 := by
            have hd' : t1 * t2 + ((y2 : ℤ) - y1) * ((y4 : ℤ) - y1) = 0 := hdot
            rw [hy21] at hd'; exact hd'
          linarith
        have h0 := (mul_eq_zero.mp hfac).resolve_left ht1_ne
        linarith
      have ht2_ne : t2 ≠ 0 := by
        intro h; apply hneq41; exact Prod.ext (by omega) (by omega)
      refine ⟨((x1, y1), true, t1, t2), ?_, ?_⟩
      · simp only [diagParam, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_image, Finset.mem_univ, true_and, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
          ↓reduceIte]
        exact ⟨⟨⟨hx1, hy1⟩, ⟨(t1 + n).toNat, by omega, by omega⟩, ⟨(t2 + n).toNat, by omega, by omega⟩⟩, by omega⟩
      · simp only [↓reduceIte, Prod.mk.injEq, true_and]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · have ht1_ne : t1 ≠ 0 := by
        intro h; apply hneq12; exact Prod.ext (by omega) (by omega)
      have hvy : (y4 : ℤ) - y1 = t2 := by
        have hfac : t1 * (t2 - ((y4 : ℤ) - y1)) = 0 := by
          have hy21 : (y2 : ℤ) - y1 = -t1 := by omega
          have : t1 * t2 + (-t1) * ((y4 : ℤ) - y1) = 0 := by
            have hd' : t1 * t2 + ((y2 : ℤ) - y1) * ((y4 : ℤ) - y1) = 0 := hdot
            rw [hy21] at hd'; exact hd'
          linarith
        have h0 := (mul_eq_zero.mp hfac).resolve_left ht1_ne
        linarith
      have ht2_ne : t2 ≠ 0 := by
        intro h; apply hneq41; exact Prod.ext (by omega) (by omega)
      refine ⟨((x1, y1), false, t1, t2), ?_, ?_⟩
      · simp only [diagParam, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_image, Finset.mem_univ, true_and, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
          Bool.false_eq_true, ↓reduceIte]
        exact ⟨⟨⟨hx1, hy1⟩, ⟨(t1 + n).toNat, by omega, by omega⟩, ⟨(t2 + n).toNat, by omega, by omega⟩⟩, by omega⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_352095.main := by
  intro n hn
  refine ⟨labelled_axis n, ?_⟩
  rw [diag_card_eq n]
  rcases Finset.mem_Icc.mp hn with ⟨hn1, hn2⟩
  interval_cases n <;> decide +kernel

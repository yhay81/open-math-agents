import OMAStatements.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24
import Mathlib

open OMA.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24

private abbrev Q := ℤ × ℤ × ℤ

private def ptsI : List Q :=
  [(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1),
   (1,1,0), (1,-1,0), (-1,1,0), (-1,-1,0),
   (1,0,1), (1,0,-1), (-1,0,1), (-1,0,-1),
   (0,1,1), (0,1,-1), (0,-1,1), (0,-1,-1)]

private def normSqI (a : Q) : ℤ := a.1 * a.1 + a.2.1 * a.2.1 + a.2.2 * a.2.2
private def dotI (a b : Q) : ℤ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

private lemma ptsI_len : ptsI.length = 18 := by decide
private lemma ptsI_nodup : ptsI.Nodup := by decide
private lemma ptsI_norm : ∀ a ∈ ptsI, normSqI a = 1 ∨ normSqI a = 2 := by decide
private lemma ptsI_dot11 : ∀ a ∈ ptsI, ∀ b ∈ ptsI, a ≠ b →
    normSqI a = 1 → normSqI b = 1 → dotI a b ≤ 0 := by decide
private lemma ptsI_dot22 : ∀ a ∈ ptsI, ∀ b ∈ ptsI, a ≠ b →
    normSqI a = 2 → normSqI b = 2 → dotI a b ≤ 1 := by decide
private lemma ptsI_dot12 : ∀ a ∈ ptsI, ∀ b ∈ ptsI,
    normSqI a = 1 → normSqI b = 2 → dotI a b ≤ 1 := by decide

private noncomputable def sc : ℝ := (Real.sqrt 2)⁻¹

private noncomputable def toP (a : Q) : Point :=
  if normSqI a = 1 then ((a.1 : ℝ), (a.2.1 : ℝ), (a.2.2 : ℝ))
  else ((a.1 : ℝ) * sc, (a.2.1 : ℝ) * sc, (a.2.2 : ℝ) * sc)

private lemma sc_props : 0 < sc ∧ sc ^ 2 = (2 : ℝ)⁻¹ ∧ 2 * sc = Real.sqrt 2 ∧ (2 : ℝ)⁻¹ ≤ sc ∧ sc < 1 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsc_pos : 0 < sc := inv_pos.mpr hpos
  have hsc_sq : sc ^ 2 = (2 : ℝ)⁻¹ := by
    unfold sc; rw [inv_pow, hsq]
  have h2sc : 2 * sc = Real.sqrt 2 := by
    unfold sc; field_simp [hpos.ne']; linarith [hsq]
  have hhalf : (2 : ℝ)⁻¹ ≤ sc := by nlinarith [hsc_sq, hsc_pos]
  have hlt1 : sc < 1 := by nlinarith [hsc_sq, hsc_pos]
  exact ⟨hsc_pos, hsc_sq, h2sc, hhalf, hlt1⟩

private lemma toP_dot_self (a : Q) (ha : a ∈ ptsI) : dot (toP a) (toP a) = 1 := by
  obtain ⟨_, hsc_sq, _, _, _⟩ := sc_props
  rcases ptsI_norm a ha with h1 | h2
  · unfold toP dot; simp only [h1, ite_true]
    have : (a.1 : ℝ) * a.1 + (a.2.1 : ℝ) * a.2.1 + (a.2.2 : ℝ) * a.2.2 = 1 := by
      exact_mod_cast h1
    linarith
  · unfold toP dot; simp only [h2, show (2 : ℤ) ≠ 1 by norm_num, ite_false]
    have : (a.1 : ℝ) * a.1 + (a.2.1 : ℝ) * a.2.1 + (a.2.2 : ℝ) * a.2.2 = 2 := by
      exact_mod_cast h2
    calc (a.1 : ℝ) * sc * ((a.1 : ℝ) * sc) + (a.2.1 : ℝ) * sc * ((a.2.1 : ℝ) * sc) +
          (a.2.2 : ℝ) * sc * ((a.2.2 : ℝ) * sc)
        = ((a.1 : ℝ) * a.1 + (a.2.1 : ℝ) * a.2.1 + (a.2.2 : ℝ) * a.2.2) * sc ^ 2 := by ring
      _ = 2 * (2 : ℝ)⁻¹ := by rw [this, hsc_sq]
      _ = 1 := by norm_num

private lemma toP_injOn : Set.InjOn toP {a : Q | a ∈ ptsI} := by
  obtain ⟨hsc_pos, _, _, _, hsc_lt1⟩ := sc_props
  have hcoord : ∀ x y : ℤ, x ∈ ({-1, 0, 1} : Set ℤ) → y ∈ ({-1, 0, 1} : Set ℤ) →
      (x : ℝ) = (y : ℝ) * sc → x = 0 ∧ y = 0 := by
    intro x y hx hy h
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp at h ⊢ <;> linarith
  have hmem : ∀ a ∈ ptsI, a.1 ∈ ({-1, 0, 1} : Set ℤ) ∧ a.2.1 ∈ ({-1, 0, 1} : Set ℤ) ∧
      a.2.2 ∈ ({-1, 0, 1} : Set ℤ) := by
    have hd : ∀ a ∈ ptsI,
        (a.1 = -1 ∨ a.1 = 0 ∨ a.1 = 1) ∧
        (a.2.1 = -1 ∨ a.2.1 = 0 ∨ a.2.1 = 1) ∧
        (a.2.2 = -1 ∨ a.2.2 = 0 ∨ a.2.2 = 1) := by decide
    intro a ha
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hd a ha
  intro a ha b hb heq
  change a ∈ ptsI at ha
  change b ∈ ptsI at hb
  by_cases ha1 : normSqI a = 1 <;> by_cases hb1 : normSqI b = 1
  · simp only [toP, ha1, hb1, ite_true, Prod.mk.injEq] at heq
    ext
    · exact_mod_cast heq.1
    · exact_mod_cast heq.2.1
    · exact_mod_cast heq.2.2
  · simp only [toP, ha1, hb1, ite_true, ite_false, Prod.mk.injEq] at heq
    have hm := hmem a ha; have hn := hmem b hb
    have h1 := (hcoord a.1 b.1 hm.1 hn.1 heq.1).1
    have h2 := (hcoord a.2.1 b.2.1 hm.2.1 hn.2.1 heq.2.1).1
    have h3 := (hcoord a.2.2 b.2.2 hm.2.2 hn.2.2 heq.2.2).1
    simp [normSqI, h1, h2, h3] at ha1
  · simp only [toP, ha1, hb1, ite_true, ite_false, Prod.mk.injEq] at heq
    have hm := hmem a ha; have hn := hmem b hb
    have h1 := (hcoord b.1 a.1 hn.1 hm.1 heq.1.symm).1
    have h2 := (hcoord b.2.1 a.2.1 hn.2.1 hm.2.1 heq.2.1.symm).1
    have h3 := (hcoord b.2.2 a.2.2 hn.2.2 hm.2.2 heq.2.2.symm).1
    simp [normSqI, h1, h2, h3] at hb1
  · simp only [toP, ha1, hb1, ite_false, Prod.mk.injEq] at heq
    ext
    · exact_mod_cast mul_right_cancel₀ hsc_pos.ne' heq.1
    · exact_mod_cast mul_right_cancel₀ hsc_pos.ne' heq.2.1
    · exact_mod_cast mul_right_cancel₀ hsc_pos.ne' heq.2.2

theorem OMA.solution :
    type_of% @OMA.S_wp_tammes_problem_for_numbers_of_nodes_greater_than_14_except_24.main := by
  classical
  obtain ⟨hsc_pos, hsc_sq, h2sc, hhalf, _⟩ := sc_props
  refine ⟨ptsI.toFinset.image toP, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn]
    · rw [List.toFinset_card_of_nodup ptsI_nodup, ptsI_len]
    · intro a ha b hb heq
      exact toP_injOn (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) heq
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    exact toP_dot_self a (List.mem_toFinset.mp ha)
  · intro p hp q hq hne
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨b, hb, rfl⟩
    have ha' : a ∈ ptsI := List.mem_toFinset.mp ha
    have hb' : b ∈ ptsI := List.mem_toFinset.mp hb
    have hab : a ≠ b := fun h => hne (by rw [h])
    have hda : dot (toP a) (toP a) = 1 := toP_dot_self a ha'
    have hdb : dot (toP b) (toP b) = 1 := toP_dot_self b hb'
    have hch : chordSq (toP a) (toP b) = 2 - 2 * dot (toP a) (toP b) := by
      unfold chordSq dot at hda hdb ⊢
      linarith
    rw [hch, ← h2sc]
    have hdot_le : dot (toP a) (toP b) ≤ sc := by
      rcases ptsI_norm a ha' with ha1 | ha2 <;> rcases ptsI_norm b hb' with hb1 | hb2
      · unfold toP dot; simp only [ha1, hb1, ite_true]
        have hd : (dotI a b : ℝ) ≤ 0 := by exact_mod_cast ptsI_dot11 a ha' b hb' hab ha1 hb1
        unfold dotI at hd; push_cast at hd; linarith
      · unfold toP dot; simp only [ha1, hb2, show (2 : ℤ) ≠ 1 by norm_num, ite_true, ite_false]
        have hd : (dotI a b : ℝ) ≤ 1 := by exact_mod_cast ptsI_dot12 a ha' b hb' ha1 hb2
        unfold dotI at hd; push_cast at hd
        nlinarith [hsc_pos]
      · unfold toP dot; simp only [ha2, hb1, show (2 : ℤ) ≠ 1 by norm_num, ite_true, ite_false]
        have hd : (dotI b a : ℝ) ≤ 1 := by exact_mod_cast ptsI_dot12 b hb' a ha' hb1 ha2
        unfold dotI at hd; push_cast at hd
        nlinarith [hsc_pos]
      · unfold toP dot; simp only [ha2, hb2, show (2 : ℤ) ≠ 1 by norm_num, ite_false]
        have hd : (dotI a b : ℝ) ≤ 1 := by exact_mod_cast ptsI_dot22 a ha' b hb' hab ha2 hb2
        unfold dotI at hd; push_cast at hd
        nlinarith [hsc_sq, hhalf]
    linarith

import OMAStatements.S_mo_336383
import Mathlib

open OMA.S_mo_336383

private lemma good_le_blocks (A : List ℕ) (n : ℕ) (h : Good n A) :
    n ≤ A.length * (A.length + 1) / 2 := by
  let S : Finset (Fin A.length × Fin A.length) :=
    Finset.univ.filter fun p => p.1.val ≤ p.2.val
  let f : Fin A.length × Fin A.length → ℕ :=
    fun p => ((A.drop p.1.val).take (p.2.val + 1 - p.1.val)).sum
  have hsub : Finset.Icc 1 n ⊆ S.image f := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
    obtain ⟨i, j, hij, hj, hsum⟩ := h m hm1 hmn
    refine Finset.mem_image.mpr ⟨(⟨i, by omega⟩, ⟨j - 1, by omega⟩), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · show ((A.drop i).take (j - 1 + 1 - i)).sum = m
      rwa [show j - 1 + 1 = j by omega]
  have hcard1 : n ≤ S.card := by
    calc n = (Finset.Icc 1 n).card := by simp
      _ ≤ (S.image f).card := Finset.card_le_card hsub
      _ ≤ S.card := Finset.card_image_le
  have hcardS : S.card = A.length * (A.length + 1) / 2 := by
    have : ∀ k : ℕ, (Finset.univ.filter fun p : Fin k × Fin k => p.1.val ≤ p.2.val).card =
        k * (k + 1) / 2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : (Finset.univ.filter fun p : Fin (k + 1) × Fin (k + 1) => p.1.val ≤ p.2.val).card =
            (Finset.univ.filter fun p : Fin k × Fin k => p.1.val ≤ p.2.val).card + (k + 1) := by
          rw [Finset.card_filter, Fintype.sum_prod_type_right, Fin.sum_univ_castSucc]
          have hlast : ∑ i : Fin (k + 1), (if i.val ≤ (Fin.last k).val then (1 : ℕ) else 0) = k + 1 := by
            simp [show ∀ i : Fin (k + 1), i.val ≤ k by intro i; omega]
          rw [hlast]
          congr 1
          rw [Finset.card_filter, Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Fin.sum_univ_castSucc]
          have hno : ¬ (Fin.last k).val ≤ j.castSucc.val := by simp
          simp
        rw [hstep, ih]
        have heq : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
        omega
    exact this A.length
  omega

private lemma good_4_blocks (a b c d n : ℕ) (h : Good n [a, b, c, d]) (m : ℕ)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    m ∈ ({a, b, c, d, a + b, b + c, c + d, a + b + c, b + c + d, a + b + c + d} : Finset ℕ) := by
  obtain ⟨i, j, hij, hj, hsum⟩ := h m hm1 hmn
  simp only [List.length_cons, List.length_nil] at hj
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp at hsum ⊢ <;> omega
  · have : j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with rfl | rfl | rfl <;> simp at hsum ⊢ <;> omega
  · have : j = 3 ∨ j = 4 := by omega
    rcases this with rfl | rfl <;> simp at hsum ⊢ <;> omega
  · have : j = 4 := by omega
    subst this; simp at hsum ⊢; omega

private lemma not_achievable_4_10 : ¬ Achievable 4 10 := by
  rintro ⟨A, hlen, hpos, hgood⟩
  match A, hlen with
  | [a, b, c, d], _ =>
    have ha : 0 < a := hpos a (by simp)
    have hb : 0 < b := hpos b (by simp)
    have hc : 0 < c := hpos c (by simp)
    have hd : 0 < d := hpos d (by simp)
    let L : List ℕ := [a, b, c, d, a + b, b + c, c + d, a + b + c, b + c + d, a + b + c + d]
    let S : Finset ℕ := L.toFinset
    have hsub : Finset.Icc 1 10 ⊆ S := by
      intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
      have := good_4_blocks a b c d 10 hgood m hm1 hmn
      simpa [S, L] using this
    have hScard : S.card ≤ 10 := by
      calc S.card ≤ L.length := List.toFinset_card_le L
        _ = 10 := by simp [L]
    have hSeq : S = Finset.Icc 1 10 := by
      have hcard_eq : (Finset.Icc 1 10).card = 10 := by decide
      have h1 : Finset.Icc 1 10 = S :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      exact h1.symm
    have hnodup : L.Nodup := by
      have hcardeq : L.toFinset.card = L.length := by
        show S.card = 10; rw [hSeq]; simp
      have haux : ∀ l : List ℕ, l.toFinset.card = l.length → l.Nodup := by
        intro l
        induction l with
        | nil => intro _; exact List.nodup_nil
        | cons x xs ih =>
          intro hlen'
          rw [List.toFinset_cons] at hlen'
          by_cases hx : x ∈ xs
          · have hmem : x ∈ xs.toFinset := List.mem_toFinset.mpr hx
            rw [Finset.insert_eq_of_mem hmem] at hlen'
            have hle := List.toFinset_card_le xs
            simp only [List.length_cons] at hlen'
            omega
          · have hmem : x ∉ xs.toFinset := fun hm => hx (List.mem_toFinset.mp hm)
            rw [Finset.card_insert_of_notMem hmem] at hlen'
            simp only [List.length_cons] at hlen'
            exact List.nodup_cons.mpr ⟨hx, ih (by omega)⟩
      exact haux L hcardeq
    have htot_mem : a + b + c + d ∈ Finset.Icc 1 10 := by
      rw [← hSeq]; simp [S, L]
    have htot_le : a + b + c + d ≤ 10 := (Finset.mem_Icc.mp htot_mem).2
    have htot_ge : 10 ≤ a + b + c + d := by
      have h10 : 10 ∈ S := by rw [hSeq]; simp
      simp only [S, L, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h10
      omega
    have htot : a + b + c + d = 10 := by omega
    simp only [L, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, and_true] at hnodup
    have h1 : a ∈ ({1, 2, 3, 4} : Finset ℕ) ∧ b ∈ ({1, 2, 3, 4} : Finset ℕ) ∧
        c ∈ ({1, 2, 3, 4} : Finset ℕ) ∧ d ∈ ({1, 2, 3, 4} : Finset ℕ) := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega
    have hcheck : ∀ x : Fin 4, ∀ y : Fin 4, ∀ z : Fin 4, ∀ w : Fin 4,
        (x.val + 1) + (y.val + 1) + (z.val + 1) + (w.val + 1) = 10 →
        ¬ ([x.val + 1, y.val + 1, z.val + 1, w.val + 1,
            (x.val + 1) + (y.val + 1), (y.val + 1) + (z.val + 1), (z.val + 1) + (w.val + 1),
            (x.val + 1) + (y.val + 1) + (z.val + 1), (y.val + 1) + (z.val + 1) + (w.val + 1),
            (x.val + 1) + (y.val + 1) + (z.val + 1) + (w.val + 1)].Nodup) := by
      decide
    have hfa : a - 1 < 4 := by simp at h1; omega
    have hfb : b - 1 < 4 := by simp at h1; omega
    have hfc : c - 1 < 4 := by simp at h1; omega
    have hfd : d - 1 < 4 := by simp at h1; omega
    have hres := hcheck ⟨a - 1, hfa⟩ ⟨b - 1, hfb⟩ ⟨c - 1, hfc⟩ ⟨d - 1, hfd⟩
      (by dsimp; omega)
    apply hres
    simpa [L, show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega,
      show c - 1 + 1 = c by omega, show d - 1 + 1 = d by omega] using hnodup

theorem OMA.solution : type_of% @OMA.S_mo_336383.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine ⟨[1], rfl, by decide, ?_⟩
    intro m hm1 hmn
    have : m = 1 := by omega
    subst this; exact ⟨0, 1, by omega, by decide, by decide⟩
  · rintro n ⟨A, hlen, _, hgood⟩
    have := good_le_blocks A n hgood
    rw [hlen] at this; omega
  · refine ⟨[1, 2], rfl, by decide, ?_⟩
    intro m hm1 hmn
    interval_cases m
    · exact ⟨0, 1, by omega, by decide, by decide⟩
    · exact ⟨1, 2, by omega, by decide, by decide⟩
    · exact ⟨0, 2, by omega, by decide, by decide⟩
  · rintro n ⟨A, hlen, _, hgood⟩
    have := good_le_blocks A n hgood
    rw [hlen] at this; omega
  · refine ⟨[1, 3, 2], rfl, by decide, ?_⟩
    intro m hm1 hmn
    interval_cases m
    · exact ⟨0, 1, by omega, by decide, by decide⟩
    · exact ⟨2, 3, by omega, by decide, by decide⟩
    · exact ⟨1, 2, by omega, by decide, by decide⟩
    · exact ⟨0, 2, by omega, by decide, by decide⟩
    · exact ⟨1, 3, by omega, by decide, by decide⟩
    · exact ⟨0, 3, by omega, by decide, by decide⟩
  · rintro n ⟨A, hlen, _, hgood⟩
    have := good_le_blocks A n hgood
    rw [hlen] at this; omega
  · refine ⟨[1, 1, 4, 3], rfl, by decide, ?_⟩
    intro m hm1 hmn
    interval_cases m
    · exact ⟨0, 1, by omega, by decide, by decide⟩
    · exact ⟨0, 2, by omega, by decide, by decide⟩
    · exact ⟨3, 4, by omega, by decide, by decide⟩
    · exact ⟨2, 3, by omega, by decide, by decide⟩
    · exact ⟨1, 3, by omega, by decide, by decide⟩
    · exact ⟨0, 3, by omega, by decide, by decide⟩
    · exact ⟨2, 4, by omega, by decide, by decide⟩
    · exact ⟨1, 4, by omega, by decide, by decide⟩
    · exact ⟨0, 4, by omega, by decide, by decide⟩
  · rintro n ⟨A, hlen, hpos, hgood⟩
    by_contra hgt
    push Not at hgt
    exact not_achievable_4_10 ⟨A, hlen, hpos, fun m hm1 hmn => hgood m hm1 (by omega)⟩

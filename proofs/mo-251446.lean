import OMAStatements.S_mo_251446
import Mathlib

open OMA.S_mo_251446

private def lexLe {n d : ℕ} (a b : Mono n d) : Prop := a = b ∨ lexLt a b

private lemma lexLt_irrefl {n d : ℕ} (a : Mono n d) : ¬ lexLt a a := by
  rintro ⟨k, _, hk⟩
  exact lt_irrefl _ hk

private lemma lexLt_trans {n d : ℕ} {a b c : Mono n d}
    (hab : lexLt a b) (hbc : lexLt b c) : lexLt a c := by
  rcases hab with ⟨k1, h1, hlt1⟩
  rcases hbc with ⟨k2, h2, hlt2⟩
  rcases lt_trichotomy k1 k2 with h | rfl | h
  · refine ⟨k1, fun m hm => (h1 m hm).trans (h2 m (lt_trans hm h)), ?_⟩
    rw [← h2 k1 h]; exact hlt1
  · exact ⟨k1, fun m hm => (h1 m hm).trans (h2 m hm), lt_trans hlt1 hlt2⟩
  · refine ⟨k2, fun m hm => (h1 m (lt_trans hm h)).trans (h2 m hm), ?_⟩
    rw [h1 k2 h]; exact hlt2

private lemma lexLt_trichotomy {n d : ℕ} (a b : Mono n d) :
    lexLt a b ∨ a = b ∨ lexLt b a := by
  by_cases h : a = b
  · exact Or.inr (Or.inl h)
  · have hne : ∃ k : Fin n, a.val k ≠ b.val k := by
      by_contra hall
      push Not at hall
      exact h (Subtype.ext (funext hall))
    let : DecidablePred (fun k : Fin n => a.val k ≠ b.val k) := Classical.decPred _
    have hS : (Finset.univ.filter (fun k : Fin n => a.val k ≠ b.val k)).Nonempty := by
      rcases hne with ⟨k, hk⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    let k := (Finset.univ.filter (fun k : Fin n => a.val k ≠ b.val k)).min' hS
    have hk_ne : a.val k ≠ b.val k := (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2
    have hprev : ∀ m : Fin n, m < k → a.val m = b.val m := by
      intro m hm
      by_contra hmn
      have hm_mem : m ∈ Finset.univ.filter (fun k : Fin n => a.val k ≠ b.val k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmn⟩
      exact not_le_of_gt hm (Finset.min'_le _ _ hm_mem)
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · exact Or.inl ⟨k, hprev, hlt⟩
    · exact Or.inr (Or.inr ⟨k, fun m hm => (hprev m hm).symm, hgt⟩)

private lemma lexLt_asymm {n d : ℕ} {a b : Mono n d} (h : lexLt a b) : ¬ lexLt b a :=
  fun h' => lexLt_irrefl a (lexLt_trans h h')

private lemma lexLt_raiseMove {n d : ℕ} (e : Mono n d) (i j : Fin n)
    (hij : i < j) (hj : 0 < e.val j) : lexLt e (raiseMove e i j hij hj) := by
  refine ⟨i, fun m hm => ?_, ?_⟩
  · simp [raiseMove, ne_of_lt hm, ne_of_lt (lt_trans hm hij)]
  · simp [raiseMove]

private lemma exists_lexMin {n d : ℕ} (A : Finset (Mono n d)) (hA : A.Nonempty) :
    ∃ m ∈ A, ∀ x ∈ A, m = x ∨ lexLt m x := by
  induction A using Finset.induction_on with
  | empty => exact absurd hA Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hmin⟩ := ih hs
      rcases lexLt_trichotomy a m with hlt | rfl | hgt
      · refine ⟨a, Finset.mem_insert_self a s, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact Or.inl rfl
        · rcases hmin x hxs with rfl | hmx
          · exact Or.inr hlt
          · exact Or.inr (lexLt_trans hlt hmx)
      · refine ⟨a, Finset.mem_insert_self a s, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact Or.inl rfl
        · exact hmin x hxs
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact Or.inr hgt
        · exact hmin x hxs
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, Finset.mem_insert_self a ∅, fun x hx => by
        simp at hx; exact Or.inl hx.symm⟩

private lemma exists_lexMax {n d : ℕ} (A : Finset (Mono n d)) (hA : A.Nonempty) :
    ∃ m ∈ A, ∀ x ∈ A, x = m ∨ lexLt x m := by
  induction A using Finset.induction_on with
  | empty => exact absurd hA Finset.not_nonempty_empty
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm, hmax⟩ := ih hs
      rcases lexLt_trichotomy a m with hlt | rfl | hgt
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact Or.inr hlt
        · exact hmax x hxs
      · refine ⟨a, Finset.mem_insert_self a s, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact Or.inl rfl
        · exact hmax x hxs
      · refine ⟨a, Finset.mem_insert_self a s, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact Or.inl rfl
        · rcases hmax x hxs with rfl | hxm
          · exact Or.inr hgt
          · exact Or.inr (lexLt_trans hxm hgt)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, Finset.mem_insert_self a ∅, fun x hx => by
        simp at hx; exact Or.inl hx⟩

private lemma isLexSegment_stronglyStable {n d : ℕ} (L : Finset (Mono n d))
    (hL : IsLexSegment L) : StronglyStable L := by
  intro e he i j hij hj
  exact hL e he (raiseMove e i j hij hj) (lexLt_raiseMove e i j hij hj)

private lemma connected_to_lex_aux {n d : ℕ} (L : Finset (Mono n d)) (hL : IsLexSegment L) :
    ∀ k : ℕ, ∀ S : Finset (Mono n d), (S \ L).card = k → StronglyStable S →
      S.card = L.card → Connected S L := by
  intro k
  induction k with
  | zero =>
    intro S hk hS hcard
    have hsub : S ⊆ L := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk)
    have heq : S = L := Finset.eq_of_subset_of_card_le hsub hcard.ge
    subst heq
    exact Connected.refl S hS
  | succ k ih =>
    intro S hk hS hcard
    have hSL_ne : (S \ L).Nonempty := Finset.card_pos.mp (by omega)
    have hLS_ne : (L \ S).Nonempty := by
      apply Finset.card_pos.mp
      have h1 : (S \ L).card + (S ∩ L).card = S.card := Finset.card_sdiff_add_card_inter S L
      have h2 : (L \ S).card + (L ∩ S).card = L.card := Finset.card_sdiff_add_card_inter L S
      rw [Finset.inter_comm L S] at h2
      omega
    obtain ⟨e, he_mem, he_min⟩ := exists_lexMin (S \ L) hSL_ne
    obtain ⟨e', he'_mem, he'_max⟩ := exists_lexMax (L \ S) hLS_ne
    have heS : e ∈ S := (Finset.mem_sdiff.mp he_mem).1
    have heL : e ∉ L := (Finset.mem_sdiff.mp he_mem).2
    have he'L : e' ∈ L := (Finset.mem_sdiff.mp he'_mem).1
    have he'S : e' ∉ S := (Finset.mem_sdiff.mp he'_mem).2
    let T : Finset (Mono n d) := insert e' (S.erase e)
    have hT_ss : StronglyStable T := by
      intro x hx i j hij hj
      set y := raiseMove x i j hij hj
      have hxy : lexLt x y := lexLt_raiseMove x i j hij hj
      rcases Finset.mem_insert.mp hx with rfl | hx_er
      · have hyL : y ∈ L := hL x he'L y hxy
        have hy_not_LS : y ∉ L \ S := by
          intro hmem
          rcases he'_max y hmem with hyeq | hlt
          · exact lexLt_irrefl _ (hyeq ▸ hxy)
          · exact lexLt_asymm hxy hlt
        have hyS : y ∈ S := by
          by_contra hynS
          exact hy_not_LS (Finset.mem_sdiff.mpr ⟨hyL, hynS⟩)
        have hye : y ≠ e := by
          intro heq
          rw [heq] at hyL
          exact heL hyL
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hye, hyS⟩)
      · have hxS : x ∈ S := (Finset.mem_erase.mp hx_er).2
        have hyS : y ∈ S := hS x hxS i j hij hj
        have hye : y ≠ e := by
          intro heq
          rw [heq] at hxy
          have hxL : x ∈ L := by
            by_contra hxnL
            have hx_SL : x ∈ S \ L := Finset.mem_sdiff.mpr ⟨hxS, hxnL⟩
            rcases he_min x hx_SL with hxeq | hlt
            · exact lexLt_irrefl _ (hxeq ▸ hxy)
            · exact lexLt_asymm hxy hlt
          exact heL (hL x hxL e hxy)
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hye, hyS⟩)
    have hswap : SingleSwap S T := ⟨e, heS, e', he'S, rfl⟩
    have hT_diff : T \ L = (S \ L).erase e := by
      ext x
      simp only [T, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hne, hxS⟩, hxnL⟩
        · exact absurd he'L hxnL
        · exact ⟨hne, hxS, hxnL⟩
      · rintro ⟨hne, hxS, hxnL⟩
        exact ⟨Or.inr ⟨hne, hxS⟩, hxnL⟩
    have hT_card_diff : (T \ L).card = k := by
      rw [hT_diff, Finset.card_erase_of_mem he_mem, hk]
      omega
    have hT_card : T.card = L.card := by
      have hne' : e' ∉ S.erase e := fun h => he'S (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hne', Finset.card_erase_of_mem heS]
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨e, heS⟩
      omega
    exact Connected.step hS hT_ss hswap (ih T hT_card_diff hT_ss hT_card)

private lemma exists_lexSegment_of_card {n d : ℕ} [Fintype (Mono n d)] :
    ∀ k : ℕ, k ≤ Fintype.card (Mono n d) →
      ∃ L : Finset (Mono n d), IsLexSegment L ∧ L.card = k := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨∅, fun e he => absurd he (Finset.notMem_empty e), rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨L, hL, hcard⟩ := ih (Nat.le_of_succ_le hk)
    have hcomp_ne : ((Finset.univ : Finset (Mono n d)) \ L).Nonempty := by
      apply Finset.card_pos.mp
      have h1 : ((Finset.univ : Finset (Mono n d)) \ L).card + (Finset.univ ∩ L).card =
          (Finset.univ : Finset (Mono n d)).card := Finset.card_sdiff_add_card_inter _ _
      rw [Finset.univ_inter, Finset.card_univ, hcard] at h1
      omega
    obtain ⟨m, hm_mem, hm_max⟩ := exists_lexMax (Finset.univ \ L) hcomp_ne
    have hm_not : m ∉ L := (Finset.mem_sdiff.mp hm_mem).2
    refine ⟨insert m L, ?_, ?_⟩
    · intro e he e' hee'
      rcases Finset.mem_insert.mp he with rfl | heL
      · by_contra he'L
        have he'_mem : e' ∈ Finset.univ \ L :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ e', fun h => he'L (Finset.mem_insert_of_mem h)⟩
        rcases hm_max e' he'_mem with rfl | hlt
        · exact lexLt_irrefl _ hee'
        · exact lexLt_asymm hee' hlt
      · exact Finset.mem_insert_of_mem (hL e heL e' hee')
    · rw [Finset.card_insert_of_notMem hm_not, hcard]

private noncomputable def mono_fintype (n d : ℕ) : Fintype (Mono n d) :=
  Fintype.ofInjective (fun e : Mono n d => (fun i => (⟨e.val i, by
    have hle : e.val i ≤ ∑ j : Fin n, e.val j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [e.property] at hle; omega⟩ : Fin (d + 1)))) (by
    intro a b hab
    apply Subtype.ext
    funext i
    have hi := congrFun hab i
    exact congrArg Fin.val hi)

theorem OMA.solution : type_of% @OMA.S_mo_251446.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n d L hL
    exact isLexSegment_stronglyStable L hL
  · intro n d S L hS hL hcard
    exact connected_to_lex_aux L hL (S \ L).card S rfl hS hcard
  · intro n d S T hS hT hcard
    let : Fintype (Mono n d) := mono_fintype n d
    have hle : S.card ≤ Fintype.card (Mono n d) := by
      simpa [Finset.card_univ] using Finset.card_le_univ S
    obtain ⟨L, hL, hLcard⟩ := exists_lexSegment_of_card (n := n) (d := d) S.card hle
    exact ⟨L, hL,
      connected_to_lex_aux L hL (S \ L).card S rfl hS hLcard.symm,
      connected_to_lex_aux L hL (T \ L).card T rfl hT (hcard.symm.trans hLcard.symm)⟩

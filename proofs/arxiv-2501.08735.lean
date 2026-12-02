import OMAStatements.S_arxiv_2501_08735
import Mathlib

/-!
Proof of arxiv-2501.08735. A vertex `v` has at most `d` neighbours of the other colour, so any
set of neighbours of `v` coloured differently from `v` has at most `d` elements.
Clique: if a clique of size `r ≥ 2d + 1` had both colours, each colour class inside it would
consist of differently coloured neighbours of a vertex of the other class, so both classes have
at most `d` vertices and `r ≤ 2d`. Complete bipartite `A, B`: write `A = A₁ ⊔ A₀`, `B = B₁ ⊔ B₀`
by colour. A vertex of `A` of colour `b` bounds the part of `B` of the other colour by `d`, and
symmetrically; with `|A|, |B| ≥ 2d ≥ d + 1` and `max ≥ 2d + 1`, linear arithmetic rules out two
colours on `A ∪ B`.
-/

open OMA.S_arxiv_2501_08735

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_08735.main := by
  intro V _ _ G _ d c hd hc
  obtain ⟨-, -, hdeg⟩ := hc
  have nb : ∀ v (S : Finset V), (∀ w ∈ S, G.Adj v w ∧ c w ≠ c v) → S.card ≤ d := by
    intro v S hS
    refine le_trans (Finset.card_le_card ?_) (hdeg v)
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hS w hw
  have split : ∀ (S : Finset V),
      (S.filter fun x => c x = true).card + (S.filter fun x => c x = false).card = S.card := by
    intro S
    have := Finset.card_filter_add_card_filter_not (s := S) (fun x => c x = true)
    simpa using this
  refine ⟨?_, ?_⟩
  · intro r K hr hK v hv w hw
    by_contra hvw
    have hadj : ∀ x ∈ K, ∀ y ∈ K, c x ≠ c y → G.Adj x y := by
      intro x hx y hy hxy
      have hne : x ≠ y := fun h => hxy (h ▸ rfl)
      exact hK.1 hx hy hne
    have h1 : (K.filter fun x => c x ≠ c v).card ≤ d := by
      apply nb v
      intro x hx
      simp only [Finset.mem_filter] at hx
      exact ⟨hadj v hv x hx.1 (Ne.symm hx.2), hx.2⟩
    have h2 : (K.filter fun x => ¬ c x ≠ c v).card ≤ d := by
      apply nb w
      intro x hx
      simp only [Finset.mem_filter, not_not] at hx
      refine ⟨hadj w hw x hx.1 ?_, ?_⟩
      · rw [hx.2]; exact Ne.symm hvw
      · rw [hx.2]; exact hvw
    have := Finset.card_filter_add_card_filter_not (s := K) (fun x => c x ≠ c v)
    rw [hK.2] at this
    omega
  · intro r s A B hAB hA hB hcomp hmin hmax v hv w hw
    by_contra hvw
    -- a vertex of one side bounds the other colour on the other side
    have bound : ∀ (P Q : Finset V), (∀ a ∈ P, ∀ b ∈ Q, G.Adj a b ∨ G.Adj b a) →
        ∀ b : Bool, (∃ a ∈ P, c a = b) → (Q.filter fun x => c x = !b).card ≤ d := by
      intro P Q hPQ b ⟨a, ha, hab⟩
      apply nb a
      intro x hx
      simp only [Finset.mem_filter] at hx
      refine ⟨?_, ?_⟩
      · rcases hPQ a ha x hx.1 with h | h
        · exact h
        · exact h.symm
      · rw [hx.2, hab]; cases b <;> simp
    have hAB' : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b ∨ G.Adj b a := fun a ha b hb => Or.inl (hcomp a ha b hb)
    have hBA' : ∀ a ∈ B, ∀ b ∈ A, G.Adj a b ∨ G.Adj b a := fun a ha b hb => Or.inr (hcomp b hb a ha)
    have ex : ∀ (P : Finset V) (b : Bool), (P.filter fun x => c x = b).card = 0 ∨
        ∃ a ∈ P, c a = b := by
      intro P b
      rcases Nat.eq_zero_or_pos (P.filter fun x => c x = b).card with h | h
      · exact Or.inl h
      · obtain ⟨a, ha⟩ := Finset.card_pos.1 h
        simp only [Finset.mem_filter] at ha
        exact Or.inr ⟨a, ha.1, ha.2⟩
    have cA := split A
    have cB := split B
    have e1 := ex A true
    have e2 := ex A false
    have e3 := ex B true
    have e4 := ex B false
    have k1 : (A.filter fun x => c x = true).card = 0 ∨ (B.filter fun x => c x = false).card ≤ d :=
      e1.imp id fun h => by simpa using bound A B hAB' true h
    have k2 : (A.filter fun x => c x = false).card = 0 ∨ (B.filter fun x => c x = true).card ≤ d :=
      e2.imp id fun h => by simpa using bound A B hAB' false h
    have k3 : (B.filter fun x => c x = true).card = 0 ∨ (A.filter fun x => c x = false).card ≤ d :=
      e3.imp id fun h => by simpa using bound B A hBA' true h
    have k4 : (B.filter fun x => c x = false).card = 0 ∨ (A.filter fun x => c x = true).card ≤ d :=
      e4.imp id fun h => by simpa using bound B A hBA' false h
    -- both colours occur on `A ∪ B`
    have occ : ∀ u ∈ A ∪ B, ∀ b : Bool, c u = b →
        1 ≤ (A.filter fun x => c x = b).card + (B.filter fun x => c x = b).card := by
      intro u hu b hub
      rcases Finset.mem_union.1 hu with h | h
      · have : 0 < (A.filter fun x => c x = b).card :=
          Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨h, hub⟩⟩
        omega
      · have : 0 < (B.filter fun x => c x = b).card :=
          Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨h, hub⟩⟩
        omega
    have o1 := occ v hv (c v) rfl
    have o2 := occ w hw (c w) rfl
    rw [hA] at cA
    rw [hB] at cB
    have hmin' : 2 * d ≤ r ∧ 2 * d ≤ s := by constructor <;> omega
    rcases Bool.eq_false_or_eq_true (c v) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (c w) with h2 | h2
    · exact hvw (h1.trans h2.symm)
    · rw [h1] at o1; rw [h2] at o2
      rcases Nat.le_total r s with h | h
      · rw [max_eq_right h] at hmax; omega
      · rw [max_eq_left h] at hmax; omega
    · rw [h1] at o1; rw [h2] at o2
      rcases Nat.le_total r s with h | h
      · rw [max_eq_right h] at hmax; omega
      · rw [max_eq_left h] at hmax; omega
    · exact hvw (h1.trans h2.symm)

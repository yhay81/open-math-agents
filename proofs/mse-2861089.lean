import OMAStatements.S_mse_2861089
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2861089.main := by
  intro V _ colour hsym
  have hramsey : ∀ (k : ℕ), ∀ a b : ℕ, a + b = k → ∀ s : Finset V,
      (a + b).choose a ≤ s.card →
      (∃ t ⊆ s, a + 1 ≤ t.card ∧ OMA.S_mse_2861089.monochromatic colour true t) ∨
      (∃ t ⊆ s, b + 1 ≤ t.card ∧ OMA.S_mse_2861089.monochromatic colour false t) := by
    intro k
    induction k with
    | zero =>
      intro a b hab s hs
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb
      simp only [add_zero, Nat.choose_self] at hs
      have hpos : 0 < s.card := by omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      left
      refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, by simp, ?_⟩
      intro x hx y hy hxy
      simp only [Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy
    | succ k ih =>
      intro a b hab s hs
      cases a with
      | zero =>
        simp only [zero_add, Nat.choose_zero_right] at hs
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
        left
        refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, by simp, ?_⟩
        intro x hx y hy hxy
        simp only [Finset.mem_singleton] at hx hy
        exact absurd (hx.trans hy.symm) hxy
      | succ a' =>
        cases b with
        | zero =>
          simp only [add_zero, Nat.choose_self] at hs
          obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
          right
          refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, by simp, ?_⟩
          intro x hx y hy hxy
          simp only [Finset.mem_singleton] at hx hy
          exact absurd (hx.trans hy.symm) hxy
        | succ b' =>
          have hchoose_pos : 0 < (a' + 1 + (b' + 1)).choose (a' + 1) :=
            Nat.choose_pos (by omega)
          obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
          set rest := s.erase v
          set red := rest.filter (fun x => colour v x = true)
          set blue := rest.filter (fun x => colour v x = false)
          have hpart : red.card + blue.card = rest.card := by
            have := Finset.card_filter_add_card_filter_not (s := rest) (fun x => colour v x = true)
            have hneg : rest.filter (fun x => ¬ colour v x = true) = blue := by
              ext x; simp only [blue, Finset.mem_filter]; cases colour v x <;> simp
            rwa [hneg] at this
          have hrest_card : rest.card + 1 = s.card := Finset.card_erase_add_one hv
          have hpascal : (a' + 1 + (b' + 1)).choose (a' + 1) =
              (a' + (b' + 1)).choose a' + (a' + 1 + b').choose (a' + 1) := by
            rw [show a' + 1 + (b' + 1) = (a' + b' + 1) + 1 by omega, Nat.choose_succ_succ]
            congr 1 <;> congr 1 <;> omega
          have hcase : (a' + (b' + 1)).choose a' ≤ red.card ∨ (a' + 1 + b').choose (a' + 1) ≤ blue.card := by
            omega
          rcases hcase with hred | hblue
          · rcases ih a' (b' + 1) (by omega) red hred with ⟨t, ht, htc, htm⟩ | ⟨t, ht, htc, htm⟩
            · left
              have hvt : v ∉ t := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (ht h)).1).1 rfl
              refine ⟨insert v t, ?_, ?_, ?_⟩
              · intro x hx
                simp only [Finset.mem_insert] at hx
                rcases hx with rfl | hx
                · exact hv
                · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (ht hx)).1
              · rw [Finset.card_insert_of_notMem hvt]; omega
              · intro x hx y hy hxy
                simp only [Finset.mem_insert] at hx hy
                rcases hx with rfl | hx <;> rcases hy with rfl | hy
                · exact absurd rfl hxy
                · exact (Finset.mem_filter.mp (ht hy)).2
                · rw [hsym]; exact (Finset.mem_filter.mp (ht hx)).2
                · exact htm x hx y hy hxy
            · right
              exact ⟨t, fun x hx => Finset.mem_of_mem_erase (Finset.mem_filter.mp (ht hx)).1, htc, htm⟩
          · rcases ih (a' + 1) b' (by omega) blue hblue with ⟨t, ht, htc, htm⟩ | ⟨t, ht, htc, htm⟩
            · left
              exact ⟨t, fun x hx => Finset.mem_of_mem_erase (Finset.mem_filter.mp (ht hx)).1, htc, htm⟩
            · right
              have hvt : v ∉ t := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (ht h)).1).1 rfl
              refine ⟨insert v t, ?_, ?_, ?_⟩
              · intro x hx
                simp only [Finset.mem_insert] at hx
                rcases hx with rfl | hx
                · exact hv
                · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (ht hx)).1
              · rw [Finset.card_insert_of_notMem hvt]; omega
              · intro x hx y hy hxy
                simp only [Finset.mem_insert] at hx hy
                rcases hx with rfl | hx <;> rcases hy with rfl | hy
                · exact absurd rfl hxy
                · exact (Finset.mem_filter.mp (ht hy)).2
                · rw [hsym]; exact (Finset.mem_filter.mp (ht hx)).2
                · exact htm x hx y hy hxy
  refine ⟨fun a b s hs => hramsey (a + b) a b rfl s hs, ?_⟩
  intro n s hs
  have hle : (n + n).choose n ≤ 4 ^ n := by
    have hsum : (n + n).choose n ≤ ∑ k ∈ Finset.range (n + n + 1), (n + n).choose k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    rw [Nat.sum_range_choose] at hsum
    have hpow : 2 ^ (n + n) = 4 ^ n := by
      rw [show n + n = 2 * n by omega, pow_mul]; norm_num
    rwa [hpow] at hsum
  rcases hramsey (n + n) n n rfl s (le_trans hle hs) with ⟨t, ht, htc, htm⟩ | ⟨t, ht, htc, htm⟩
  · exact ⟨true, t, ht, htc, htm⟩
  · exact ⟨false, t, ht, htc, htm⟩

import OMAStatements.S_opg_circular_choosability_of_planar_graphs
import Mathlib

theorem OMA.solution : type_of% @OMA.S_opg_circular_choosability_of_planar_graphs.main := by
  constructor
  · intro p L hL
    have h0 : (L 0).Nonempty := Finset.card_pos.mp (by have := hL 0; omega)
    rcases h0 with ⟨c0, hc0⟩
    have h1 : (L 1 \ {c0}).Nonempty := Finset.card_pos.mp (by
      have := Finset.le_card_sdiff {c0} (L 1)
      have := hL 1
      simp only [Finset.card_singleton] at *
      omega)
    rcases h1 with ⟨c1, hc1⟩
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hc1
    have h2 : (L 2 \ {c0, c1}).Nonempty := Finset.card_pos.mp (by
      have := Finset.le_card_sdiff {c0, c1} (L 2)
      have hc : ({c0, c1} : Finset (Fin p)).card ≤ 2 := Finset.card_le_two
      have := hL 2
      omega)
    rcases h2 with ⟨c2, hc2⟩
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc2
    have h3 : (L 3 \ {c0, c1, c2}).Nonempty := Finset.card_pos.mp (by
      have := Finset.le_card_sdiff {c0, c1, c2} (L 3)
      have hc : ({c0, c1, c2} : Finset (Fin p)).card ≤ 3 := Finset.card_le_three
      have := hL 3
      omega)
    rcases h3 with ⟨c3, hc3⟩
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc3
    refine ⟨![c0, c1, c2, c3], ?_, ?_⟩
    · intro v; fin_cases v <;> simp [hc0, hc1.1, hc2.1, hc3.1]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
  · rintro ⟨c, hc⟩
    have := Fintype.card_le_of_injective c hc
    simp at this

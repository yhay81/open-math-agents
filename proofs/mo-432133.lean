import OMAStatements.S_mo_432133
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_432133.main := by
  intro A hA v
  by_cases hv0 : v = 0
  · exact Or.inl hv0
  by_cases hvA : v ∈ A
  · exact Or.inr (Or.inl hvA)
  right; right
  by_contra hno
  push Not at hno
  have hge3 : 3 ≤ A.card := by
    obtain ⟨x, hxA, hx⟩ := hA ![1, 0] (by decide) 0
    obtain ⟨y, hyA, hy⟩ := hA ![1, 0] (by decide) 1
    have hxy : x ≠ y := by
      rintro rfl
      have : (0 : ZMod 2) ≠ 1 := by decide
      exact this (hx.symm.trans hy)
    have hne : x + y ≠ 0 := by
      intro h
      apply hxy
      funext i
      have hi := congrFun h i
      simp only [Pi.add_apply, Pi.zero_apply] at hi
      have hz : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
      exact hz _ _ hi
    let u : OMA.S_mo_432133.V := ![(x + y) 1, (x + y) 0]
    have hu : u ≠ 0 := by
      intro h
      apply hne
      funext i
      fin_cases i
      · simpa [u] using congrFun h 1
      · simpa [u] using congrFun h 0
    have huxy : (∑ i, u i * x i) = (∑ i, u i * y i) := by
      simp only [Fin.sum_univ_two, u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Pi.add_apply]
      have hz : ∀ a b c d : ZMod 2, (b + d) * a + (a + c) * b = (b + d) * c + (a + c) * d := by decide
      exact hz (x 0) (x 1) (y 0) (y 1)
    obtain ⟨z, hzA, hz⟩ := hA u hu (∑ i, u i * x i + 1)
    have hzx : z ≠ x := by
      rintro rfl
      have : (1 : ZMod 2) ≠ 0 := by decide
      exact this (by linear_combination -hz)
    have hzy : z ≠ y := by
      rintro rfl
      rw [huxy] at hz
      have : (1 : ZMod 2) ≠ 0 := by decide
      exact this (by linear_combination -hz)
    have hsub : ({x, y, z} : Finset OMA.S_mo_432133.V) ⊆ A := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hcard3 : ({x, y, z} : Finset OMA.S_mo_432133.V).card = 3 := by
      simp [Finset.card_insert_of_notMem, hxy, hzx.symm, hzy.symm]
    exact hcard3 ▸ Finset.card_le_card hsub
  have hAeq : A = Finset.univ.erase v := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      exact Finset.mem_erase.mpr ⟨fun h => hvA (h ▸ hw), Finset.mem_univ w⟩
    · have hc : (Finset.univ.erase v : Finset OMA.S_mo_432133.V).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
        decide
      omega
  have h0A : (0 : OMA.S_mo_432133.V) ∈ A := by
    rw [hAeq]; exact Finset.mem_erase.mpr ⟨Ne.symm hv0, Finset.mem_univ 0⟩
  have hex2 : ∃ w : OMA.S_mo_432133.V, w ≠ 0 ∧ w ≠ v := by
    have hcard_lt : ({0, v} : Finset OMA.S_mo_432133.V).card < (Finset.univ : Finset OMA.S_mo_432133.V).card := by
      have h1 : ({0, v} : Finset OMA.S_mo_432133.V).card ≤ 2 := Finset.card_le_two
      have h2 : (Finset.univ : Finset OMA.S_mo_432133.V).card = 4 := by decide
      omega
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    exact ⟨w, hw.1, hw.2⟩
  obtain ⟨w, hw0, hwv⟩ := hex2
  have hwvv : w + v ≠ v := fun h => hw0 (by simpa using h)
  exact hno w (by rw [hAeq]; exact Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩)
    (w + v) (by rw [hAeq]; exact Finset.mem_erase.mpr ⟨hwvv, Finset.mem_univ _⟩)
    (by
      funext i
      have hz : ∀ a b : ZMod 2, a + (a + b) = b := by decide
      exact hz (w i) (v i))

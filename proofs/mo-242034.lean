import OMAStatements.S_mo_242034
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_242034.main := by
  classical
  intro G X _ _ _ _ htrans hcard
  have hne : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  by_contra hall
  push Not at hall
  have hstab : ∀ x : X, (Finset.univ.filter fun g : G => g • x = x).card * Fintype.card X =
      Fintype.card G := by
    intro x
    have hcard_x : (Finset.univ.filter fun g : G => g • x = x).card =
        Fintype.card (MulAction.stabilizer G x) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun g hg => ⟨g, (Finset.mem_filter.mp hg).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congr_arg Subtype.val h)
        (fun ⟨g, hg⟩ _ => ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, rfl⟩)
    have horb : MulAction.orbit G x = Set.univ := by
      ext y; simp only [Set.mem_univ, iff_true]
      exact MulAction.exists_smul_eq G x y
    have h1 := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x
    have h2 : Fintype.card (MulAction.orbit G x) = Fintype.card X := by
      have : (MulAction.orbit G x : Set X) = Set.univ := horb
      exact Fintype.card_congr ((Equiv.setCongr this).trans (Equiv.Set.univ X))
    rw [hcard_x, mul_comm]
    rw [← h2]
    exact h1
  have hsum_eq : (∑ g : G, (Finset.univ.filter fun x : X => g • x = x).card) * Fintype.card X =
      Fintype.card G * Fintype.card X := by
    rw [Finset.sum_mul]
    calc ∑ g : G, (Finset.univ.filter fun x : X => g • x = x).card * Fintype.card X
        = (∑ g : G, ∑ x : X, if g • x = x then 1 else 0) * Fintype.card X := by
          rw [← Finset.sum_mul]
          congr 1; apply Finset.sum_congr rfl; intro g _; rw [Finset.card_filter]
      _ = (∑ x : X, ∑ g : G, if g • x = x then 1 else 0) * Fintype.card X := by
          rw [Finset.sum_comm]
      _ = ∑ x : X, (Finset.univ.filter fun g : G => g • x = x).card * Fintype.card X := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro x _; rw [Finset.card_filter]
      _ = ∑ _x : X, Fintype.card G := by
          apply Finset.sum_congr rfl; intro x _; exact hstab x
      _ = Fintype.card X * Fintype.card G := by simp
      _ = Fintype.card G * Fintype.card X := mul_comm _ _
  have hsum : ∑ g : G, (Finset.univ.filter fun x : X => g • x = x).card = Fintype.card G :=
    Nat.eq_of_mul_eq_mul_right (by omega) hsum_eq
  have hge : ∀ g : G, 1 ≤ (Finset.univ.filter fun x : X => g • x = x).card := by
    intro g
    obtain ⟨x, hx⟩ := hall g
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have h1 : (Finset.univ.filter fun x : X => (1 : G) • x = x).card = Fintype.card X := by
    simp [Finset.filter_true_of_mem]
  have hgt : Fintype.card G < ∑ g : G, (Finset.univ.filter fun x : X => g • x = x).card := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G)), h1]
    have hrest : (Finset.univ.erase (1 : G)).card ≤
        ∑ g ∈ Finset.univ.erase (1 : G), (Finset.univ.filter fun x : X => g • x = x).card := by
      calc (Finset.univ.erase (1 : G)).card
          = ∑ _g ∈ Finset.univ.erase (1 : G), 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun g _ => hge g
    have hcardG : (Finset.univ.erase (1 : G)).card + 1 = Fintype.card G :=
      Finset.card_erase_add_one (Finset.mem_univ (1 : G))
    omega
  omega

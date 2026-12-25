import OMAStatements.S_mo_249345
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_249345.main := by
  have hsum : ∀ σ : Fin 6 → Fin 3,
      OMA.S_mo_249345.load σ 0 + OMA.S_mo_249345.load σ 1 + OMA.S_mo_249345.load σ 2 = 49 := by
    intro σ
    have htot : ∑ j : Fin 3, OMA.S_mo_249345.load σ j = ∑ i : Fin 6, OMA.S_mo_249345.xs i := by
      simp only [OMA.S_mo_249345.load]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    have hxs : ∑ i : Fin 6, OMA.S_mo_249345.xs i = 49 := by decide
    rw [Fin.sum_univ_three] at htot
    omega
  have hle_m : ∀ (σ : Fin 6 → Fin 3) (j : Fin 3),
      OMA.S_mo_249345.load σ j ≤ OMA.S_mo_249345.makespan σ := fun σ j =>
    Finset.le_sup (f := OMA.S_mo_249345.load σ) (Finset.mem_univ j)
  have hxs_le : ∀ (σ : Fin 6 → Fin 3) (i : Fin 6),
      OMA.S_mo_249345.xs i ≤ OMA.S_mo_249345.load σ (σ i) := fun σ i => by
    calc OMA.S_mo_249345.xs i
        = (if σ i = σ i then OMA.S_mo_249345.xs i else 0) := by simp
      _ ≤ ∑ k : Fin 6, if σ k = σ i then OMA.S_mo_249345.xs k else 0 :=
          Finset.single_le_sum (f := fun k => if σ k = σ i then OMA.S_mo_249345.xs k else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hsplit_load : ∀ (σ : Fin 6 → Fin 3),
      OMA.S_mo_249345.load σ (σ 0) = 13 ∨
      OMA.S_mo_249345.load σ (σ 0) = 19 ∨
      22 ≤ OMA.S_mo_249345.load σ (σ 0) := by
    intro σ
    have hrem : OMA.S_mo_249345.load σ (σ 0) = 13 +
        ∑ i ∈ Finset.univ.erase (0 : Fin 6), if σ i = σ 0 then OMA.S_mo_249345.xs i else 0 := by
      simp only [OMA.S_mo_249345.load]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 6))]
      simp [OMA.S_mo_249345.xs]
    let s : Fin 6 → Nat := fun i => if σ i = σ 0 then OMA.S_mo_249345.xs i else 0
    have h1 : s 1 = 0 ∨ s 1 = 9 := by dsimp [s, OMA.S_mo_249345.xs]; split_ifs <;> simp
    have h2 : s 2 = 0 ∨ s 2 = 9 := by dsimp [s, OMA.S_mo_249345.xs]; split_ifs <;> simp
    have h3 : s 3 = 0 ∨ s 3 = 6 := by dsimp [s, OMA.S_mo_249345.xs]; split_ifs <;> simp
    have h4 : s 4 = 0 ∨ s 4 = 6 := by dsimp [s, OMA.S_mo_249345.xs]; split_ifs <;> simp
    have h5 : s 5 = 0 ∨ s 5 = 6 := by dsimp [s, OMA.S_mo_249345.xs]; split_ifs <;> simp
    have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin 6), s i = s 1 + s 2 + s 3 + s 4 + s 5 := by
      rw [show Finset.univ.erase (0 : Fin 6) = {1, 2, 3, 4, 5} by decide]
      simp [add_assoc]
    rw [hrem, hrest]
    omega
  have harith : ∀ x y z : ℕ, x + y + z = 49 → (x = 13 ∨ x = 19 ∨ 22 ≤ x) →
      811 ≤ x ^ 2 + y ^ 2 + z ^ 2 ∧ (x ^ 2 + y ^ 2 + z ^ 2 = 811 → x = 19 ∧ y = 15 ∧ z = 15) := by
    intro x y z hs hx
    rcases hx with rfl | rfl | hx
    · have hsumZ : (y : ℤ) + z = 36 := by omega
      have hid : 2 * ((y : ℤ) ^ 2 + z ^ 2) = (y + z) ^ 2 + (y - z) ^ 2 := by ring
      have hgeZ : (817 : ℤ) ≤ 13 ^ 2 + (y : ℤ) ^ 2 + z ^ 2 := by
        nlinarith [sq_nonneg ((y : ℤ) - z)]
      have hge : 817 ≤ 13 ^ 2 + y ^ 2 + z ^ 2 := by exact_mod_cast hgeZ
      exact ⟨by omega, by omega⟩
    · have hsumZ : (y : ℤ) + z = 30 := by omega
      have hid : 2 * ((y : ℤ) ^ 2 + z ^ 2) = (y + z) ^ 2 + (y - z) ^ 2 := by ring
      have hgeZ : (811 : ℤ) ≤ 19 ^ 2 + (y : ℤ) ^ 2 + z ^ 2 := by
        nlinarith [sq_nonneg ((y : ℤ) - z)]
      have hge : 811 ≤ 19 ^ 2 + y ^ 2 + z ^ 2 := by exact_mod_cast hgeZ
      refine ⟨hge, fun heq => ?_⟩
      have heqZ : (19 : ℤ) ^ 2 + (y : ℤ) ^ 2 + z ^ 2 = 811 := by exact_mod_cast heq
      have hsq0 : ((y : ℤ) - z) ^ 2 = 0 := by nlinarith [sq_nonneg ((y : ℤ) - z)]
      have hyz : (y : ℤ) = z := by nlinarith
      exact ⟨rfl, by omega, by omega⟩
    · have hsumZ : (x : ℤ) + y + z = 49 := by exact_mod_cast hs
      have hxZ : (22 : ℤ) ≤ x := by exact_mod_cast hx
      have hge : 2 * ((x : ℤ) ^ 2 + y ^ 2 + z ^ 2) ≥ 3 * (x : ℤ) ^ 2 - 98 * x + 2401 := by
        nlinarith [sq_nonneg ((y : ℤ) - z)]
      have hgt : 3 * (x : ℤ) ^ 2 - 98 * x + 2401 > 1622 := by
        nlinarith [sq_nonneg ((x : ℤ) - 22)]
      have hgeN : 812 ≤ x ^ 2 + y ^ 2 + z ^ 2 := by
        have : (812 : ℤ) ≤ (x : ℤ) ^ 2 + y ^ 2 + z ^ 2 := by linarith
        exact_mod_cast this
      exact ⟨by omega, by omega⟩
  have hsq_ge : ∀ σ : Fin 6 → Fin 3, 811 ≤ OMA.S_mo_249345.sumsq σ := by
    intro σ
    have hs := hsum σ
    have hsp := hsplit_load σ
    have hss : OMA.S_mo_249345.sumsq σ =
        OMA.S_mo_249345.load σ 0 ^ 2 + OMA.S_mo_249345.load σ 1 ^ 2 + OMA.S_mo_249345.load σ 2 ^ 2 := by
      simp [OMA.S_mo_249345.sumsq, Fin.sum_univ_three]
    rw [hss]
    have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases hfin3 (σ 0) with h0 | h0 | h0 <;> rw [h0] at hsp
    · exact (harith _ _ _ hs hsp).1
    · have := (harith (OMA.S_mo_249345.load σ 1) (OMA.S_mo_249345.load σ 0) (OMA.S_mo_249345.load σ 2)
        (by omega) hsp).1
      linarith
    · have := (harith (OMA.S_mo_249345.load σ 2) (OMA.S_mo_249345.load σ 0) (OMA.S_mo_249345.load σ 1)
        (by omega) hsp).1
      linarith
  refine ⟨⟨![0, 1, 1, 2, 2, 2], by decide⟩, ?_,
    ![0, 1, 2, 0, 1, 2], hsq_ge, by decide, ?_⟩
  · intro σ
    have hs := hsum σ
    have hsp := hsplit_load σ
    have h0 := hle_m σ 0
    have h1 := hle_m σ 1
    have h2 := hle_m σ 2
    have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases hfin3 (σ 0) with hs0 | hs0 | hs0 <;> rw [hs0] at hsp <;>
      rcases hsp with h | h | h <;> omega
  · intro τ hτ
    have hval : OMA.S_mo_249345.sumsq ![0, 1, 2, 0, 1, 2] = 811 := by decide
    rw [hval] at hτ
    have hss : OMA.S_mo_249345.sumsq τ =
        OMA.S_mo_249345.load τ 0 ^ 2 + OMA.S_mo_249345.load τ 1 ^ 2 + OMA.S_mo_249345.load τ 2 ^ 2 := by
      simp [OMA.S_mo_249345.sumsq, Fin.sum_univ_three]
    rw [hss] at hτ
    have hs := hsum τ
    have hsp := hsplit_load τ
    have habc : OMA.S_mo_249345.load τ 0 ≤ 19 ∧ OMA.S_mo_249345.load τ 1 ≤ 19 ∧ OMA.S_mo_249345.load τ 2 ≤ 19 := by
      have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
      rcases hfin3 (τ 0) with h0 | h0 | h0 <;> rw [h0] at hsp
      · rcases (harith _ _ _ hs hsp).2 hτ with ⟨h1, h2, h3⟩; omega
      · rcases (harith (OMA.S_mo_249345.load τ 1) (OMA.S_mo_249345.load τ 0) (OMA.S_mo_249345.load τ 2)
          (by omega) hsp).2 (by linarith) with ⟨h1, h2, h3⟩; omega
      · rcases (harith (OMA.S_mo_249345.load τ 2) (OMA.S_mo_249345.load τ 0) (OMA.S_mo_249345.load τ 1)
          (by omega) hsp).2 (by linarith) with ⟨h1, h2, h3⟩; omega
    refine Finset.sup_le fun j _ => ?_
    have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases hfin3 j with hj | hj | hj <;> rw [hj]
    · exact habc.1
    · exact habc.2.1
    · exact habc.2.2

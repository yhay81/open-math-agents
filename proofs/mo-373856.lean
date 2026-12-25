import OMAStatements.S_mo_373856
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_373856.main := by
  refine ⟨?_, by decide, ?_⟩
  · intro p hp h5
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have h3 : p % 3 = 1 ∨ p % 3 = 2 := by
      have hne0 : p % 3 ≠ 0 := by
        intro h0
        have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        have := (hp.eq_one_or_self_of_dvd 3 hd).resolve_left (by omega)
        omega
      omega
    have h8 : 8 ∣ (p - 5) * (p - 7) := by
      have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases hmod4 with h1 | h3'
      · have hd1 : 2 ∣ (p - 7) := by omega
        have hd2 : 4 ∣ (p - 5) := by omega
        obtain ⟨a, ha⟩ := hd2; obtain ⟨b, hb⟩ := hd1
        exact ⟨a * b, by rw [ha, hb]; ring⟩
      · have hd1 : 2 ∣ (p - 5) := by omega
        have hd2 : 4 ∣ (p - 7) := by omega
        obtain ⟨a, ha⟩ := hd1; obtain ⟨b, hb⟩ := hd2
        exact ⟨a * b, by rw [ha, hb]; ring⟩
    have h3d : 3 ∣ (p - 5) * (p - 7) := by
      rcases h3 with h1 | h2
      · exact dvd_mul_of_dvd_right (by omega) _
      · exact dvd_mul_of_dvd_left (by omega) _
    have hcop : Nat.Coprime 8 3 := by decide
    exact hcop.mul_dvd_of_dvd_of_dvd h8 h3d
  · intro T _ _ P hord
    have hdvd : 19 ∣ Fintype.card T := hord ▸ addOrderOf_dvd_card
    have hle : 19 ≤ Fintype.card T := Nat.le_of_dvd Fintype.card_pos hdvd
    refine ⟨hdvd, hle, fun hcard ↦ ⟨?_, ?_⟩⟩
    · intro Q hQ
      have hd : addOrderOf Q ∣ 19 := hcard ▸ addOrderOf_dvd_card
      have hne1 : addOrderOf Q ≠ 1 := fun h1 ↦ hQ (by simpa [h1] using addOrderOf_nsmul_eq_zero Q)
      exact ((by decide : Nat.Prime 19).eq_one_or_self_of_dvd _ hd).resolve_left hne1
    · let f : Fin 19 → T := fun k ↦ k.val • P
      have hinj : Function.Injective f := by
        intro i j hij
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have hsub : (j.val - i.val) • P = 0 := by
            have : j.val • P = i.val • P := hij.symm
            rw [← add_right_inj (i.val • P), ← add_nsmul, show i.val + (j.val - i.val) = j.val by omega,
              add_zero, this]
          have hd := addOrderOf_dvd_of_nsmul_eq_zero hsub
          rw [hord] at hd
          have := Nat.le_of_dvd (by omega) hd
          have := j.2; omega
        · have hsub : (i.val - j.val) • P = 0 := by
            have : i.val • P = j.val • P := hij
            rw [← add_right_inj (j.val • P), ← add_nsmul, show j.val + (i.val - j.val) = i.val by omega,
              add_zero, this]
          have hd := addOrderOf_dvd_of_nsmul_eq_zero hsub
          rw [hord] at hd
          have := Nat.le_of_dvd (by omega) hd
          have := i.2; omega
      have hsurj : Function.Surjective f :=
        ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by rw [Fintype.card_fin, hcard]⟩).2
      intro Q
      obtain ⟨k, hk⟩ := hsurj Q
      exact ⟨k.val, hk⟩

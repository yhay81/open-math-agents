import OMAStatements.S_mo_84207
import Mathlib

namespace OMA.S_mo_84207_P

private def oddPart (x : ℕ) : ℕ := x / 2 ^ (x.factorization 2)

private lemma oddPart_spec (x : ℕ) (hx : 0 < x) :
    2 ^ (x.factorization 2) * oddPart x = x ∧ Odd (oddPart x) := by
  have hdvd : 2 ^ (x.factorization 2) ∣ x := Nat.ordProj_dvd x 2
  have hmul : 2 ^ (x.factorization 2) * oddPart x = x := Nat.mul_div_cancel' hdvd
  refine ⟨hmul, ?_⟩
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h2
  have hpow : 2 ^ (x.factorization 2 + 1) ∣ x := by
    calc 2 ^ (x.factorization 2 + 1) = 2 ^ (x.factorization 2) * 2 := pow_succ 2 _
      _ ∣ 2 ^ (x.factorization 2) * oddPart x := mul_dvd_mul_left _ h2
      _ = x := hmul
  have hle : x.factorization 2 + 1 ≤ x.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hx.ne').mp hpow
  omega

private lemma card_odd_Icc_le (n : ℕ) :
    ((Finset.Icc 1 n).filter Odd).card ≤ (n + 1) / 2 := by
  have hsub : (Finset.Icc 1 n).filter Odd ⊆
      (Finset.range ((n + 1) / 2)).image (fun k => 2 * k + 1) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    rcases hx.2 with ⟨k, rfl⟩
    refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, rfl⟩
    omega
  calc ((Finset.Icc 1 n).filter Odd).card
      ≤ ((Finset.range ((n + 1) / 2)).image (fun k => 2 * k + 1)).card := Finset.card_le_card hsub
    _ ≤ (Finset.range ((n + 1) / 2)).card := Finset.card_image_le
    _ = (n + 1) / 2 := Finset.card_range _

end OMA.S_mo_84207_P

theorem OMA.solution : type_of% @OMA.S_mo_84207.main := by
  intro n S hS hcard
  have hmaps : ∀ x ∈ S, OMA.S_mo_84207_P.oddPart x ∈ (Finset.Icc 1 n).filter Odd := by
    intro x hx
    have hxIcc := Finset.mem_Icc.mp (hS hx)
    have hspec := OMA.S_mo_84207_P.oddPart_spec x hxIcc.1
    have hpos : 0 < OMA.S_mo_84207_P.oddPart x := Nat.pos_of_mul_pos_left (hspec.1.symm ▸ hxIcc.1)
    have hle : OMA.S_mo_84207_P.oddPart x ≤ n := by
      have : OMA.S_mo_84207_P.oddPart x ≤ x := Nat.div_le_self x _
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, hspec.2⟩
  have hlt : ((Finset.Icc 1 n).filter Odd).card < S.card :=
    lt_of_le_of_lt (OMA.S_mo_84207_P.card_odd_Icc_le n) hcard
  obtain ⟨x, hx, y, hy, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have hx0 : 0 < x := (Finset.mem_Icc.mp (hS hx)).1
  have hy0 : 0 < y := (Finset.mem_Icc.mp (hS hy)).1
  have hxs := (OMA.S_mo_84207_P.oddPart_spec x hx0).1
  have hys := (OMA.S_mo_84207_P.oddPart_spec y hy0).1
  rcases le_total (x.factorization 2) (y.factorization 2) with hle | hle
  · refine ⟨x, hx, y, hy, hne, ?_⟩
    rw [← hxs, ← hys, heq]
    exact mul_dvd_mul_right (Nat.pow_dvd_pow 2 hle) _
  · refine ⟨y, hy, x, hx, hne.symm, ?_⟩
    rw [← hxs, ← hys, heq]
    exact mul_dvd_mul_right (Nat.pow_dvd_pow 2 hle) _

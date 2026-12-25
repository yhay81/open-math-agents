import OMAStatements.S_mo_437595
import Mathlib

namespace OMA.P_mo_437595

open OMA.S_mo_437595

end OMA.P_mo_437595

open OMA.P_mo_437595 OMA.S_mo_437595 in
theorem OMA.solution : type_of% @OMA.S_mo_437595.main := by
  intro bp bm bp₁ bm₁ bp₂ bm₂ k l x y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold sig4 betti2
    refine ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega, by omega, by omega⟩
  · refine ⟨by unfold betti2; omega, by unfold sig4; omega, fun h1 h2 => ?_⟩
    unfold sat11_8 sig4 betti2 at h1 h2 ⊢
    have htri := abs_add_le ((bp₁ : ℤ) - bm₁) ((bp₂ : ℤ) - bm₂)
    rw [show (bp₁ : ℤ) - bm₁ + (bp₂ - bm₂) = (bp₁ : ℤ) + bp₂ - (bm₁ + bm₂) by ring] at htri
    push_cast at *
    linarith
  · unfold sig4 betti2
    refine ⟨by norm_num, by decide, by norm_num, by norm_num⟩
  · intro hdvd hne
    rcases hdvd with ⟨q, hq⟩
    have hqne : q ≠ 0 := fun h0 => by simp [h0] at hq; exact hne hq
    have habs : |sig4 bp bm| = 16 * |q| := by rw [hq, abs_mul]; norm_num
    have hq1 : 1 ≤ |q| := Int.one_le_abs hqne
    refine ⟨by omega, by omega, fun h => by unfold sat11_8 at h; unfold satFuruta; omega, fun hgt => by omega⟩
  · have hsig : sig4 (3 * k + l) (19 * k + l) = -16 * (k : ℤ) := by unfold sig4; push_cast; ring
    have hbet : (betti2 (3 * k + l) (19 * k + l) : ℤ) = 22 * (k : ℤ) + 2 * (l : ℤ) := by unfold betti2; push_cast; ring
    have habs : |sig4 (3 * k + l) (19 * k + l)| = 16 * (k : ℤ) := by
      rw [hsig, abs_mul, show |(-16 : ℤ)| = 16 by norm_num, abs_of_nonneg (Nat.cast_nonneg k)]
    refine ⟨⟨-(k : ℤ), by rw [hsig]; ring⟩,
      by unfold sat11_8; rw [habs, hbet]; omega,
      by rw [habs, hbet]; omega,
      fun hk => by unfold satFuruta; rw [habs, hbet]; omega⟩
  · exact ⟨by decide, ⟨x * y, by ring⟩⟩

import OMAStatements.S_mo_124578
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_124578.main := by
  intro p hp
  have hpr : p.Prime := hp.out
  refine ⟨?_, ?_, ?_⟩
  · intro f r hr
    rw [Polynomial.eval_map,
      show Polynomial.eval₂ PadicInt.toZMod (PadicInt.toZMod r) f = PadicInt.toZMod (f.eval r) from
        (Polynomial.hom_eval₂ f (RingHom.id _) PadicInt.toZMod r).symm, hr, map_zero]
  · intro f a h
    obtain ⟨r, hr, hdist, _⟩ := hensels_lemma h
    exact ⟨r, hr, hdist⟩
  · intro hp2 a ha
    dsimp only
    have hev : (Polynomial.X ^ 2 - Polynomial.C (a ^ 2)).eval a = 0 := by simp
    have hder : (Polynomial.X ^ 2 - Polynomial.C (a ^ 2)).derivative.eval a = 2 * a := by
      simp [Polynomial.derivative_pow]
    rw [hev, hder, norm_zero, norm_mul, ha, mul_one]
    have h2_norm : ‖(2 : ℤ_[p])‖ = 1 := by
      refine le_antisymm (PadicInt.norm_le_one 2) (not_lt.mp fun hlt ↦ ?_)
      have hd : (p : ℤ) ∣ 2 := (PadicInt.norm_int_lt_one_iff_dvd 2).mp (by simpa using hlt)
      have hle : p ≤ 2 := by exact_mod_cast Int.le_of_dvd (by omega) hd
      have := hpr.two_le; omega
    rw [h2_norm]; norm_num

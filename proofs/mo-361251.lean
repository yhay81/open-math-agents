import OMAStatements.S_mo_361251
import Mathlib

open OMA.S_mo_361251 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_361251.main := by
  intro f g hf hg hdf hdg hmod hodd
  have hd_f : f.degree = 2 := by rw [degree_eq_natDegree hf.ne_zero, hdf]; rfl
  have hd_g : g.degree = 2 := by rw [degree_eq_natDegree hg.ne_zero, hdg]; rfl
  have hcoeff : ∀ k : ℕ, (f.coeff k : ZMod 2) = (g.coeff k : ZMod 2) := by
    intro k
    have := congr_arg (fun p => p.coeff k) hmod
    simpa [coeff_map] using this
  have hb_par : f.coeff 1 ≡ g.coeff 1 [ZMOD 2] := by
    rw [Int.modEq_iff_dvd]
    have h := hcoeff 1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by push_cast; rw [h, sub_self])
  have hc_par : f.coeff 0 ≡ g.coeff 0 [ZMOD 2] := by
    rw [Int.modEq_iff_dvd]
    have h := hcoeff 0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by push_cast; rw [h, sub_self])
  have hdiscr_f : f.discr = f.coeff 1 ^ 2 - 4 * f.coeff 0 := by
    rw [discr_of_degree_eq_two hd_f]
    have h2 : f.coeff 2 = 1 := by rw [← hdf]; exact hf.coeff_natDegree
    rw [h2]; ring
  have hdiscr_g : g.discr = g.coeff 1 ^ 2 - 4 * g.coeff 0 := by
    rw [discr_of_degree_eq_two hd_g]
    have h2 : g.coeff 2 = 1 := by rw [← hdg]; exact hg.coeff_natDegree
    rw [h2]; ring
  rw [hdiscr_f] at hodd
  show f.discr ≡ g.discr [ZMOD 8]
  rw [hdiscr_f, hdiscr_g, Int.modEq_iff_dvd]
  rcases hodd with ⟨m, hm⟩
  rcases hb_par.dvd with ⟨u, hu⟩
  rcases hc_par.dvd with ⟨v, hv⟩
  have hbf : g.coeff 1 = f.coeff 1 + 2 * u := by linarith
  have hcf : g.coeff 0 = f.coeff 0 + 2 * v := by linarith
  have hf1_odd : Odd (f.coeff 1) := by
    by_contra he
    have : 2 ∣ f.coeff 1 := by
      rcases Int.even_or_odd (f.coeff 1) with ⟨t, ht⟩ | ho
      · exact ⟨t, by omega⟩
      · exact absurd ho he
    rcases this with ⟨t, ht⟩
    rw [ht] at hm
    have h2 : 2 ∣ 2 * m + 1 := ⟨2 * t ^ 2 - 2 * f.coeff 0, by linarith⟩
    rcases h2 with ⟨k, hk⟩
    omega
  rcases hf1_odd with ⟨t, ht⟩
  rcases Int.even_or_odd u with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · refine ⟨w * (2 * t + 1 + 2 * w) - v, ?_⟩
    rw [hbf, hcf, ht]; ring
  · refine ⟨(2 * w + 1) * (t + w + 1) - v, ?_⟩
    rw [hbf, hcf, ht]; ring

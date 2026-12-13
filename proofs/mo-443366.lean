import OMAStatements.S_mo_443366
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.Nat.GCD.Basic

open scoped Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_443366.main := by
  intro p hp k _ _ t ht
  have hp_pos : 0 < p := hp.out.pos
  have ht_ne : t ≠ 0 := by
    intro h0
    exact ht 0 (by rw [zero_pow hp_pos.ne', h0])
  set f : k[X] := Polynomial.X ^ p - Polynomial.C t
  have hf_deg : f.natDegree = p := Polynomial.natDegree_X_pow_sub_C
  have hf_ne : f ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hp_pos t
  have hf_not_unit : ¬ IsUnit f := by
    intro hu
    have hd0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hf_not_unit, fun g h hfgh => ?_⟩
  have hg_ne : g ≠ 0 := left_ne_zero_of_mul (hfgh ▸ hf_ne)
  have hh_ne : h ≠ 0 := right_ne_zero_of_mul (hfgh ▸ hf_ne)
  have hdeg_sum : g.natDegree + h.natDegree = p := by
    rw [← Polynomial.natDegree_mul hg_ne hh_ne, ← hfgh, hf_deg]
  by_cases hg0 : g.natDegree = 0
  · left
    exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by
      rw [Polynomial.degree_eq_natDegree hg_ne, hg0]; rfl)
  · by_cases hh0 : h.natDegree = 0
    · right
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree hh_ne, hh0]; rfl)
    · exfalso
      have hd_pos : 0 < g.natDegree := Nat.pos_of_ne_zero hg0
      have hd_lt : g.natDegree < p := by omega
      let L := f.SplittingField
      let ι : k →+* L := algebraMap k L
      have hι_inj : Function.Injective ι := ι.injective
      have : CharP L p := charP_of_injective_algebraMap' k p
      have : CharP L[X] p := charP_of_injective_ringHom Polynomial.C_injective p
      have hsplits : (f.map ι).Splits := Polynomial.SplittingField.splits f
      have hf_deg_ne : (f.map ι).degree ≠ 0 := by
        rw [Polynomial.degree_map_eq_of_injective hι_inj, Polynomial.degree_eq_natDegree hf_ne, hf_deg]
        exact_mod_cast hp_pos.ne'
      obtain ⟨α, hα_root⟩ := hsplits.exists_eval_eq_zero hf_deg_ne
      have hα_pow : α ^ p = ι t := by
        have hev : (f.map ι).eval α = 0 := hα_root
        simp only [f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
          sub_eq_zero] at hev
        exact hev
      have hα_ne : α ≠ 0 := by
        intro h0
        rw [h0, zero_pow hp_pos.ne'] at hα_pow
        exact ht_ne (hι_inj (by rw [← hα_pow, map_zero]))
      have hf_map : f.map ι = (Polynomial.X - Polynomial.C α) ^ p := by
        rw [sub_pow_char]
        simp only [f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
          ← hα_pow, map_pow]
      have hdvd : g.map ι ∣ (Polynomial.X - Polynomial.C α) ^ p := by
        rw [← hf_map]
        exact ⟨h.map ι, by rw [← Polynomial.map_mul]; exact congrArg (Polynomial.map ι) hfgh⟩
      have hprime : Prime (Polynomial.X - Polynomial.C α) :=
        (Polynomial.irreducible_X_sub_C α).prime
      obtain ⟨d, -, hassoc⟩ := (dvd_prime_pow hprime p).mp hdvd
      obtain ⟨u, hu⟩ := hassoc.symm
      obtain ⟨c, hc_ne, huc⟩ := Polynomial.isUnit_iff.mp u.isUnit
      have hgu : g.map ι = Polynomial.C c * (Polynomial.X - Polynomial.C α) ^ d := by
        rw [← hu, ← huc, mul_comm]
      have hd_eq : d = g.natDegree := by
        have h1 : (g.map ι).natDegree = g.natDegree := Polynomial.natDegree_map_eq_of_injective hι_inj g
        have h2 : (Polynomial.C c * (Polynomial.X - Polynomial.C α) ^ d).natDegree = d := by
          rw [Polynomial.natDegree_C_mul hc_ne.ne_zero, Polynomial.natDegree_pow,
            Polynomial.natDegree_X_sub_C, mul_one]
        rw [← h1, hgu, h2]
      subst hd_eq
      have hlc : c = ι g.leadingCoeff := by
        have h1 : (g.map ι).leadingCoeff = ι g.leadingCoeff :=
          Polynomial.leadingCoeff_map_of_injective hι_inj g
        have h2 : (Polynomial.C c * (Polynomial.X - Polynomial.C α) ^ g.natDegree).leadingCoeff = c := by
          rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
            (Polynomial.monic_X_sub_C α).pow g.natDegree |>.leadingCoeff, mul_one]
        rw [← h2, ← hgu, h1]
      have hcoeff0 : ι (g.coeff 0) = ι g.leadingCoeff * (-α) ^ g.natDegree := by
        have hev := congrArg (Polynomial.eval 0) hgu
        simp only [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
          zero_sub, hlc] at hev
        exact hev
      have hglc_ne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
      let r : k := (-1) ^ g.natDegree * (g.coeff 0 / g.leadingCoeff)
      have hα_d : α ^ g.natDegree = ι r := by
        have h1 : (-α) ^ g.natDegree = ι (g.coeff 0 / g.leadingCoeff) := by
          rw [map_div₀]
          exact eq_div_of_mul_eq (by rwa [map_ne_zero_iff ι hι_inj]) (by rw [mul_comm]; exact hcoeff0.symm)
        calc α ^ g.natDegree = (-1 : L) ^ g.natDegree * (-α) ^ g.natDegree := by
              rw [← mul_pow, neg_one_mul, neg_neg]
          _ = (-1 : L) ^ g.natDegree * ι (g.coeff 0 / g.leadingCoeff) := by rw [h1]
          _ = ι r := by simp [r]
      have hr_ne : r ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hα_d
        exact pow_ne_zero g.natDegree hα_ne hα_d
      have hcop : Nat.Coprime g.natDegree p :=
        (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd_pos hd_lt)).symm
      have hbez : (1 : ℤ) = (g.natDegree : ℤ) * Nat.gcdA g.natDegree p +
          (p : ℤ) * Nat.gcdB g.natDegree p := by
        have := Nat.gcd_eq_gcd_ab g.natDegree p
        rw [hcop.gcd_eq_one] at this
        simpa using this
      let a : k := r ^ (Nat.gcdA g.natDegree p) * t ^ (Nat.gcdB g.natDegree p)
      have hιa : ι a = α := by
        calc ι a = (ι r) ^ (Nat.gcdA g.natDegree p) * (ι t) ^ (Nat.gcdB g.natDegree p) := by
              simp [a, map_zpow₀]
          _ = (α ^ g.natDegree) ^ (Nat.gcdA g.natDegree p) * (α ^ p) ^ (Nat.gcdB g.natDegree p) := by
              rw [hα_d, hα_pow]
          _ = α ^ ((g.natDegree : ℤ) * Nat.gcdA g.natDegree p) *
              α ^ ((p : ℤ) * Nat.gcdB g.natDegree p) := by
              rw [← zpow_natCast α g.natDegree, ← zpow_mul, ← zpow_natCast α p, ← zpow_mul]
          _ = α ^ ((g.natDegree : ℤ) * Nat.gcdA g.natDegree p + (p : ℤ) * Nat.gcdB g.natDegree p) := by
              rw [← zpow_add₀ hα_ne]
          _ = α ^ (1 : ℤ) := by rw [← hbez]
          _ = α := zpow_one α
      have hap : a ^ p = t := by
        apply hι_inj
        rw [map_pow, hιa, hα_pow]
      exact ht a hap

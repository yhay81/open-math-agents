import OMAStatements.S_mo_250110
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace OMA_Helpers

open MvPolynomial

section Proof

variable (k : Type) [CommRing k] [IsDomain k]

private lemma pluckerHom_rel :
    OMA.S_mo_250110.pluckerHom k (OMA.S_mo_250110.pluckerRel k) = 0 := by
  simp [OMA.S_mo_250110.pluckerHom, OMA.S_mo_250110.pluckerRel]
  ring

private noncomputable def ev5 : MvPolynomial (Fin 6) k →ₐ[k] MvPolynomial (Fin 6) k :=
  MvPolynomial.aeval fun i => if i = 5 then 0 else X i

private lemma ev5_monomial (m : Fin 6 →₀ ℕ) (c : k) :
    ev5 k (monomial m c) = if m 5 = 0 then monomial m c else 0 := by
  have hC : ev5 k (C c) = C c := by simp [ev5]
  rw [monomial_eq, map_mul, hC, map_finsuppProd]
  by_cases h5 : m 5 = 0
  · simp only [h5, ↓reduceIte]
    congr 1
    apply Finsupp.prod_congr
    intro i hi
    have hne : i ≠ 5 := by
      intro heq
      subst heq
      exact Finsupp.mem_support_iff.mp hi h5
    simp [ev5, hne]
  · simp only [h5, ↓reduceIte]
    have hmem : (5 : Fin 6) ∈ m.support := Finsupp.mem_support_iff.mpr h5
    have hprod : m.prod (fun i n => ev5 k (X i ^ n)) = 0 := by
      rw [Finsupp.prod]
      apply Finset.prod_eq_zero hmem
      simp [ev5, zero_pow h5]
    rw [hprod, mul_zero]

private lemma coeff_ev5 (h : MvPolynomial (Fin 6) k) (m : Fin 6 →₀ ℕ) :
    coeff m (ev5 k h) = if m 5 = 0 then coeff m h else 0 := by
  conv_lhs => rw [h.as_sum]
  rw [map_sum, coeff_sum]
  calc
    ∑ x ∈ h.support, coeff m (ev5 k (monomial x (coeff x h)))
        = ∑ x ∈ h.support, if x 5 = 0 then (if x = m then coeff x h else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          rw [ev5_monomial]
          by_cases hx : x 5 = 0
          · simp [hx, coeff_monomial]
          · simp [hx]
    _ = if m 5 = 0 then coeff m h else 0 := by
          by_cases hm : m 5 = 0
          · simp only [hm, ↓reduceIte]
            by_cases hmem : m ∈ h.support
            · rw [Finset.sum_eq_single m]
              · simp [hm]
              · intro b _ hbm
                simp [hbm]
              · intro hnot; exact (hnot hmem).elim
            · rw [Finset.sum_eq_zero]
              · exact (notMem_support_iff.mp hmem).symm
              · intro b hb
                have hbm : b ≠ m := fun heq => hmem (heq ▸ hb)
                simp [hbm]
          · simp only [hm, ↓reduceIte]
            apply Finset.sum_eq_zero
            intro b _
            split_ifs with hb hbm
            · subst hbm; exact (hm hb).elim
            · rfl
            · rfl

private lemma X5_dvd_of_ev5_eq_zero {h : MvPolynomial (Fin 6) k} (hh : ev5 k h = 0) :
    X (5 : Fin 6) ∣ h := by
  refine ⟨∑ m ∈ h.support, monomial (m - Finsupp.single 5 1) (coeff m h), ?_⟩
  rw [Finset.mul_sum]
  conv_lhs => rw [h.as_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hm5 : m 5 ≠ 0 := by
    intro h0
    have hcoeff := coeff_ev5 k h m
    rw [hh, coeff_zero, if_pos h0] at hcoeff
    exact mem_support_iff.mp hm hcoeff.symm
  have hle : Finsupp.single (5 : Fin 6) 1 ≤ m := by
    intro i
    by_cases hi : i = 5
    · subst hi; simp [Nat.one_le_iff_ne_zero.mpr hm5]
    · simp [hi]
  rw [X, monomial_mul, one_mul, add_tsub_cancel_of_le hle]

private lemma ev5_pluckerRel_ne_zero :
    ev5 k (OMA.S_mo_250110.pluckerRel k) ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval (fun i : Fin 6 => if i = 2 ∨ i = 3 then (1 : k) else 0)) h0
  simp [ev5, OMA.S_mo_250110.pluckerRel] at hev

private lemma dvd_of_X5_mul_dvd {g : MvPolynomial (Fin 6) k}
    (h : OMA.S_mo_250110.pluckerRel k ∣ X 5 * g) :
    OMA.S_mo_250110.pluckerRel k ∣ g := by
  rcases h with ⟨q, hq⟩
  have hev : ev5 k (OMA.S_mo_250110.pluckerRel k) * ev5 k q = 0 := by
    rw [← map_mul, ← hq, map_mul]
    simp [ev5]
  have hq0 : ev5 k q = 0 :=
    (mul_eq_zero.mp hev).resolve_left (ev5_pluckerRel_ne_zero k)
  rcases X5_dvd_of_ev5_eq_zero k hq0 with ⟨q', hq'⟩
  refine ⟨q', ?_⟩
  have hX5 : (X (5 : Fin 6) : MvPolynomial (Fin 6) k) ≠ 0 := X_ne_zero 5
  apply mul_left_cancel₀ hX5
  calc
    X 5 * g = OMA.S_mo_250110.pluckerRel k * (X 5 * q') := by rw [hq, hq']
    _ = X 5 * (OMA.S_mo_250110.pluckerRel k * q') := by ring

private lemma dvd_of_X5_pow_mul_dvd {g : MvPolynomial (Fin 6) k} :
    ∀ d : ℕ, OMA.S_mo_250110.pluckerRel k ∣ X 5 ^ d * g →
      OMA.S_mo_250110.pluckerRel k ∣ g
  | 0, h => by simpa using h
  | d + 1, h => by
    apply dvd_of_X5_pow_mul_dvd d
    apply dvd_of_X5_mul_dvd k
    rwa [pow_succ', mul_assoc] at h

private noncomputable def spec :
    MvPolynomial (Fin 2 × Fin 4) k →ₐ[k] MvPolynomial (Fin 5) k :=
  MvPolynomial.aeval fun p =>
    match p with
    | (⟨0, _⟩, ⟨0, _⟩) => X 1
    | (⟨0, _⟩, ⟨1, _⟩) => X 3
    | (⟨0, _⟩, ⟨2, _⟩) => 1
    | (⟨0, _⟩, ⟨3, _⟩) => 0
    | (⟨1, _⟩, ⟨0, _⟩) => -X 0
    | (⟨1, _⟩, ⟨1, _⟩) => -X 2
    | (⟨1, _⟩, ⟨2, _⟩) => 0
    | (⟨1, _⟩, ⟨3, _⟩) => X 4

private noncomputable def psi : MvPolynomial (Fin 5) k →ₐ[k] MvPolynomial (Fin 5) k :=
  (spec k).comp ((OMA.S_mo_250110.pluckerHom k).comp (MvPolynomial.rename Fin.succ))

private lemma psi_X (i : Fin 5) :
    psi k (X i) =
      match i with
      | ⟨0, _⟩ => X 0
      | ⟨1, _⟩ => X 1 * X 4
      | ⟨2, _⟩ => X 2
      | ⟨3, _⟩ => X 3 * X 4
      | ⟨4, _⟩ => X 4 := by
  fin_cases i <;> simp [psi, OMA.S_mo_250110.pluckerHom, spec]

private noncomputable def shiftDeg (m : Fin 5 →₀ ℕ) : Fin 5 →₀ ℕ :=
  m + Finsupp.single 4 (m 1 + m 3)

private lemma shiftDeg_injective : Function.Injective shiftDeg := by
  intro m₁ m₂ h
  ext i
  have h0 : shiftDeg m₁ 0 = shiftDeg m₂ 0 := congrArg (fun f => f 0) h
  have h1 : shiftDeg m₁ 1 = shiftDeg m₂ 1 := congrArg (fun f => f 1) h
  have h2 : shiftDeg m₁ 2 = shiftDeg m₂ 2 := congrArg (fun f => f 2) h
  have h3 : shiftDeg m₁ 3 = shiftDeg m₂ 3 := congrArg (fun f => f 3) h
  have h4 : shiftDeg m₁ 4 = shiftDeg m₂ 4 := congrArg (fun f => f 4) h
  simp only [shiftDeg, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
    add_zero] at h0 h1 h2 h3 h4
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · change m₁ 4 = m₂ 4
    omega

private lemma psi_monomial (m : Fin 5 →₀ ℕ) (c : k) :
    psi k (monomial m c) = monomial (shiftDeg m) c := by
  have hC : psi k (C c) = C c := by simp [psi, OMA.S_mo_250110.pluckerHom, spec]
  have hm : monomial m c =
      C c * X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2 * X 3 ^ m 3 * X 4 ^ m 4 := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [Fin.prod_univ_five]
    ring
  have hs : monomial (shiftDeg m) c =
      C c * X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2 * X 3 ^ m 3 * X 4 ^ (m 4 + (m 1 + m 3)) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [Fin.prod_univ_five, shiftDeg, Finsupp.add_apply, Finsupp.single_apply,
      Fin.reduceEq, ↓reduceIte, add_zero]
    ring
  rw [hm, hs]
  simp only [map_mul, map_pow, hC, psi_X]
  rw [mul_pow, mul_pow, pow_add, pow_add]
  ring

private lemma psi_injective : Function.Injective (psi k) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  ext m
  have hc : coeff (shiftDeg m) (psi k r) = 0 := by rw [hr, coeff_zero]
  rw [r.as_sum, map_sum, coeff_sum] at hc
  simp only [psi_monomial, coeff_monomial] at hc
  have hsum :
      ∑ x ∈ r.support, (if shiftDeg x = shiftDeg m then coeff x r else 0) = coeff m r := by
    by_cases hm : m ∈ r.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hbm
        simp [shiftDeg_injective.ne hbm]
      · intro hnot; exact (hnot hm).elim
    · rw [Finset.sum_eq_zero]
      · exact (notMem_support_iff.mp hm).symm
      · intro b hb
        have hbm : b ≠ m := fun heq => hm (heq ▸ hb)
        simp [shiftDeg_injective.ne hbm]
  rw [hsum] at hc
  simpa using hc

private lemma pluckerRel_dvd_X5_pow_mul_sub (f : MvPolynomial (Fin 6) k) :
    ∃ (d : ℕ) (r₀ : MvPolynomial (Fin 5) k),
      OMA.S_mo_250110.pluckerRel k ∣ X 5 ^ d * f - MvPolynomial.rename Fin.succ r₀ := by
  let d := f.support.sup (fun m => m 0)
  let r₀ : MvPolynomial (Fin 5) k :=
    ∑ m ∈ f.support,
      C (coeff m f) * (X 0 * X 3 - X 1 * X 2) ^ (m 0) * X 4 ^ (d - m 0) *
        (∏ i : Fin 5, X i ^ (m i.succ))
  refine ⟨d, r₀, ?_⟩
  have hL :
      X 5 ^ d * f =
        ∑ m ∈ f.support,
          C (coeff m f) * (X 0 * X 5) ^ (m 0) * X 5 ^ (d - m 0) *
            (∏ i : Fin 5, X i.succ ^ (m i.succ)) := by
    conv_lhs => rw [f.as_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hle : m 0 ≤ d := Finset.le_sup (f := fun m : Fin 6 →₀ ℕ => m 0) hm
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
    calc
      X 5 ^ d * (C (coeff m f) * (X 0 ^ m 0 * ∏ i : Fin 5, X i.succ ^ m i.succ))
          = C (coeff m f) * (X 0 ^ m 0 * X 5 ^ (m 0 + (d - m 0))) *
              ∏ i : Fin 5, X i.succ ^ m i.succ := by
            rw [Nat.add_sub_of_le hle]; ring
      _ = C (coeff m f) * (X 0 * X 5) ^ m 0 * X 5 ^ (d - m 0) *
              ∏ i : Fin 5, X i.succ ^ m i.succ := by
            rw [pow_add, mul_pow]; ring
  have hR :
      MvPolynomial.rename Fin.succ r₀ =
        ∑ m ∈ f.support,
          C (coeff m f) * (X 1 * X 4 - X 2 * X 3) ^ (m 0) * X 5 ^ (d - m 0) *
            (∏ i : Fin 5, X i.succ ^ (m i.succ)) := by
    simp only [r₀, map_sum, map_mul, map_pow, map_sub, map_prod, rename_C, rename_X]
    rfl
  rw [hL, hR, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro m _
  have hfact :
      C (coeff m f) * (X 0 * X 5) ^ m 0 * X 5 ^ (d - m 0) *
          (∏ i : Fin 5, X i.succ ^ m i.succ) -
        C (coeff m f) * (X 1 * X 4 - X 2 * X 3) ^ m 0 * X 5 ^ (d - m 0) *
          (∏ i : Fin 5, X i.succ ^ m i.succ) =
      ((X 0 * X 5) ^ m 0 - (X 1 * X 4 - X 2 * X 3) ^ m 0) *
        (C (coeff m f) * X 5 ^ (d - m 0) * ∏ i : Fin 5, X i.succ ^ m i.succ) := by
    ring
  rw [hfact]
  apply dvd_mul_of_dvd_left
  have hQ : OMA.S_mo_250110.pluckerRel k = X 0 * X 5 - (X 1 * X 4 - X 2 * X 3) := by
    simp [OMA.S_mo_250110.pluckerRel]; ring
  rw [hQ]
  exact sub_dvd_pow_sub_pow (X 0 * X 5) (X 1 * X 4 - X 2 * X 3) (m 0)

end Proof

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_250110.main := by
  intro k _ _
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hf
    change OMA.S_mo_250110.pluckerHom k f = 0 at hf
    rcases OMA_Helpers.pluckerRel_dvd_X5_pow_mul_sub k f with ⟨d, r₀, ⟨q, hq⟩⟩
    have hphi_r0 : OMA.S_mo_250110.pluckerHom k (MvPolynomial.rename Fin.succ r₀) = 0 := by
      have hsub := congrArg (OMA.S_mo_250110.pluckerHom k) hq
      simp only [map_sub, map_mul, map_pow, hf, OMA_Helpers.pluckerHom_rel k,
        mul_zero, zero_mul, zero_sub, neg_eq_zero] at hsub
      exact hsub
    have hpsi_r0 : OMA_Helpers.psi k r₀ = 0 := by
      simp [OMA_Helpers.psi, hphi_r0]
    have hr0 : r₀ = 0 := OMA_Helpers.psi_injective k (by simpa using hpsi_r0)
    rw [hr0, map_zero, sub_zero] at hq
    exact OMA_Helpers.dvd_of_X5_pow_mul_dvd k d ⟨q, hq⟩
  · rintro ⟨q, rfl⟩
    change OMA.S_mo_250110.pluckerHom k (OMA.S_mo_250110.pluckerRel k * q) = 0
    rw [map_mul, OMA_Helpers.pluckerHom_rel k, zero_mul]

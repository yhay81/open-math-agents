import OMAStatements.S_mo_474120
import Mathlib.FieldTheory.SplittingField.Construction

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_474120.main := by
  intro F _ _ _ f hf
  set q := Fintype.card F
  set g := EuclideanDomain.gcd f (X ^ q - X)
  have hg_ne : g ≠ 0 := by
    intro h0
    have hdvd : g ∣ f := EuclideanDomain.gcd_dvd_left f (X ^ q - X)
    rw [h0, zero_dvd_iff] at hdvd
    exact hf hdvd
  have h1 : (∃ a : F, f.eval a = 0) ↔ 1 ≤ g.natDegree := by
    constructor
    · rintro ⟨a, ha⟩
      have hdvd_f : X - C a ∣ f := Polynomial.dvd_iff_isRoot.mpr ha
      have hdvd_xq : X - C a ∣ X ^ q - X := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
        simp [q, FiniteField.pow_card]
      have hdvd_g : X - C a ∣ g := EuclideanDomain.dvd_gcd hdvd_f hdvd_xq
      have hdeg := Polynomial.natDegree_le_of_dvd hdvd_g hg_ne
      simpa [Polynomial.natDegree_X_sub_C] using hdeg
    · intro hdeg
      have hq_gt : 1 < q := Fintype.one_lt_card
      have hxq_ne : (X ^ q - X : Polynomial F) ≠ 0 :=
        FiniteField.X_pow_card_sub_X_ne_zero F hq_gt
      have hsplits_xq : (X ^ q - X : Polynomial F).Splits := by
        rw [Polynomial.splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
          FiniteField.X_pow_card_sub_X_natDegree_eq F hq_gt]
        rfl
      have hsplits_g : g.Splits :=
        hsplits_xq.of_dvd hxq_ne (EuclideanDomain.gcd_dvd_right f (X ^ q - X))
      have hdeg_ne : g.degree ≠ 0 := by
        intro h0
        have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
        omega
      obtain ⟨a, ha⟩ := hsplits_g.exists_eval_eq_zero hdeg_ne
      obtain ⟨k, hk⟩ := EuclideanDomain.gcd_dvd_left f (X ^ q - X)
      refine ⟨a, ?_⟩
      rw [hk, Polynomial.eval_mul, ha, zero_mul]
  refine ⟨h1, h1.trans ?_⟩
  rw [Polynomial.isUnit_iff_degree_eq_zero]
  constructor
  · intro hdeg h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  · intro hne
    by_contra hlt
    push Not at hlt
    have h0 : g.natDegree = 0 := by omega
    apply hne
    exact le_antisymm (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp h0)
      (Polynomial.zero_le_degree_iff.mpr hg_ne)

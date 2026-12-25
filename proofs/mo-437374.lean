import OMAStatements.S_mo_437374
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_437374.main := by
  intro a
  dsimp only
  have h2 : ∀ i : Fin 3, MvPolynomial.pderiv i (2 : MvPolynomial (Fin 3) ℝ) = 0 := fun i => by
    rw [show (2 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C (2 : ℝ) from (map_ofNat _ 2).symm,
      MvPolynomial.pderiv_C]
  have h3 : ∀ i : Fin 3, MvPolynomial.pderiv i (3 : MvPolynomial (Fin 3) ℝ) = 0 := fun i => by
    rw [show (3 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C (3 : ℝ) from (map_ofNat _ 3).symm,
      MvPolynomial.pderiv_C]
  have hnat : ∀ (i : Fin 3) (n : ℕ),
      MvPolynomial.pderiv i (n : MvPolynomial (Fin 3) ℝ) = 0 := fun i n => by
    rw [show (n : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C (n : ℝ) from (map_natCast _ n).symm,
      MvPolynomial.pderiv_C]
  simp only [Fin.sum_univ_three, map_add, map_sub, map_neg,
    MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_pow, h2, h3, hnat]
  simp
  ring

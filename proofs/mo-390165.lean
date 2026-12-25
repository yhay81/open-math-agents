import OMAStatements.S_mo_390165
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_390165.main := by
  intro p hp G A _ _ _ _ _ hG hcop hprod
  haveI : Fintype A := Fintype.ofFinite A
  have hfix : ∀ x : A, (∀ g : G, g • x = x) → x = 1 := by
    intro x hx
    have h1 : x ^ p = 1 := by
      calc x ^ p = x ^ Fintype.card G := by rw [hG]
        _ = ∏ _g : G, x := by simp
        _ = ∏ g : G, g • x := by congr 1; funext g; exact (hx g).symm
        _ = 1 := hprod x
    have hdvd1 : orderOf x ∣ p := orderOf_dvd_of_pow_eq_one h1
    have hdvd2 : orderOf x ∣ Nat.card A := orderOf_dvd_natCard x
    have hdvd : orderOf x ∣ Nat.gcd p (Nat.card A) := Nat.dvd_gcd hdvd1 hdvd2
    rw [hcop.gcd_eq_one] at hdvd
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd)
  have hgp : IsPGroup p G := IsPGroup.of_card (by rw [Nat.card_eq_fintype_card, hG, pow_one])
  have hmod : Nat.card A ≡ Nat.card (MulAction.fixedPoints G A) [MOD p] := by
    simpa [Nat.card_eq_fintype_card] using hgp.card_modEq_card_fixedPoints A
  have hfp : Nat.card (MulAction.fixedPoints G A) = 1 := by
    haveI : Unique (MulAction.fixedPoints G A) :=
      { default := ⟨1, fun g => MulDistribMulAction.smul_one g⟩
        uniq := fun ⟨x, hx⟩ => Subtype.ext (hfix x hx) }
    exact Nat.card_unique
  rw [hfp] at hmod
  exact hmod

import OMAStatements.S_mo_280826
import Mathlib.FieldTheory.PolynomialGaloisGroup

theorem OMA.solution : type_of% @OMA.S_mo_280826.main := by
  classical
  intro F _ f hsep
  haveI : Fact (Polynomial.map (algebraMap F f.SplittingField) f).Splits :=
    ⟨Polynomial.SplittingField.splits f⟩
  let φ : f.Gal →* Equiv.Perm (f.rootSet f.SplittingField) :=
    Polynomial.Gal.galActionHom f f.SplittingField
  have hinj : Function.Injective φ :=
    Polynomial.Gal.galActionHom_injective f f.SplittingField
  have hcard_eq : Nat.card f.Gal = Nat.card φ.range :=
    Nat.card_congr (Equiv.ofInjective φ hinj)
  have hdvd : Nat.card φ.range ∣ Nat.card (Equiv.Perm (f.rootSet f.SplittingField)) :=
    Subgroup.card_subgroup_dvd_card φ.range
  rw [hcard_eq]
  have hperm : Nat.card (Equiv.Perm (f.rootSet f.SplittingField)) = f.natDegree.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    congr 1
    exact Polynomial.card_rootSet_eq_natDegree hsep (Polynomial.SplittingField.splits f)
  rwa [hperm] at hdvd

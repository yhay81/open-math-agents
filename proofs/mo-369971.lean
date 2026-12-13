import OMAStatements.S_mo_369971
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

open OMA.S_mo_369971

namespace OMA_Helpers

section Cocharacters

variable {k : Type} [CommRing k] [IsDomain k]

private lemma mul_coeff_min (f g : AddMonoidAlgebra k ℤ)
    (hf : f.coeff.support.Nonempty) (hg : g.coeff.support.Nonempty) :
    (f * g).coeff (f.coeff.support.min' hf + g.coeff.support.min' hg) =
      f.coeff (f.coeff.support.min' hf) * g.coeff (g.coeff.support.min' hg) := by
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  rw [Finset.sum_eq_single (f.coeff.support.min' hf)]
  · dsimp only
    rw [Finset.sum_eq_single (g.coeff.support.min' hg)]
    · simp
    · intro b hb hne
      have hle : g.coeff.support.min' hg ≤ b := Finset.min'_le _ b hb
      have hlt : g.coeff.support.min' hg < b := lt_of_le_of_ne hle (Ne.symm hne)
      have hne' : f.coeff.support.min' hf + b ≠
          f.coeff.support.min' hf + g.coeff.support.min' hg := by omega
      simp [hne']
    · intro hmem
      exact absurd (Finset.min'_mem _ hg) hmem
  · intro a ha hne
    refine Finset.sum_eq_zero fun b hb => ?_
    have hlea : f.coeff.support.min' hf ≤ a := Finset.min'_le _ a ha
    have hlta : f.coeff.support.min' hf < a := lt_of_le_of_ne hlea (Ne.symm hne)
    have hleb : g.coeff.support.min' hg ≤ b := Finset.min'_le _ b hb
    have hne' : a + b ≠ f.coeff.support.min' hf + g.coeff.support.min' hg := by omega
    simp [hne']
  · intro hmem
    exact absurd (Finset.min'_mem _ hf) hmem

private lemma mul_coeff_max (f g : AddMonoidAlgebra k ℤ)
    (hf : f.coeff.support.Nonempty) (hg : g.coeff.support.Nonempty) :
    (f * g).coeff (f.coeff.support.max' hf + g.coeff.support.max' hg) =
      f.coeff (f.coeff.support.max' hf) * g.coeff (g.coeff.support.max' hg) := by
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  rw [Finset.sum_eq_single (f.coeff.support.max' hf)]
  · dsimp only
    rw [Finset.sum_eq_single (g.coeff.support.max' hg)]
    · simp
    · intro b hb hne
      have hle : b ≤ g.coeff.support.max' hg := Finset.le_max' _ b hb
      have hlt : b < g.coeff.support.max' hg := lt_of_le_of_ne hle hne
      have hne' : f.coeff.support.max' hf + b ≠
          f.coeff.support.max' hf + g.coeff.support.max' hg := by omega
      simp [hne']
    · intro hmem
      exact absurd (Finset.max'_mem _ hg) hmem
  · intro a ha hne
    refine Finset.sum_eq_zero fun b hb => ?_
    have hlea : a ≤ f.coeff.support.max' hf := Finset.le_max' _ a ha
    have hlta : a < f.coeff.support.max' hf := lt_of_le_of_ne hlea hne
    have hleb : b ≤ g.coeff.support.max' hg := Finset.le_max' _ b hb
    have hne' : a + b ≠ f.coeff.support.max' hf + g.coeff.support.max' hg := by omega
    simp [hne']
  · intro hmem
    exact absurd (Finset.max'_mem _ hf) hmem

private lemma isUnit_iff_single (f : AddMonoidAlgebra k ℤ) :
    IsUnit f ↔ ∃ (c : kˣ) (m : ℤ), f = AddMonoidAlgebra.single m (c : k) := by
  constructor
  · rintro ⟨⟨f, g, hfg, hgf⟩, rfl⟩
    have hf0 : f.coeff ≠ 0 := by
      intro h
      have hf' : f = 0 := AddMonoidAlgebra.coeffEquiv.injective h
      rw [hf', zero_mul] at hfg
      exact zero_ne_one hfg
    have hg0 : g.coeff ≠ 0 := by
      intro h
      have hg' : g = 0 := AddMonoidAlgebra.coeffEquiv.injective h
      rw [hg', mul_zero] at hfg
      exact zero_ne_one hfg
    have hf : f.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf0
    have hg : g.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hg0
    set mf := f.coeff.support.min' hf
    set mg := g.coeff.support.min' hg
    set Mf := f.coeff.support.max' hf
    set Mg := g.coeff.support.max' hg
    have hmin_ne : (f * g).coeff (mf + mg) ≠ 0 := by
      rw [mul_coeff_min f g hf hg]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hf))
        (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hg))
    have hmax_ne : (f * g).coeff (Mf + Mg) ≠ 0 := by
      rw [mul_coeff_max f g hf hg]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hf))
        (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hg))
    have hone_eq : ∀ s : ℤ, (f * g).coeff s ≠ 0 → s = 0 := by
      intro s hs
      rw [hfg] at hs
      change (AddMonoidAlgebra.single (0 : ℤ) (1 : k)).coeff s ≠ 0 at hs
      rw [AddMonoidAlgebra.coeff_single_apply] at hs
      by_contra hne
      simp [Ne.symm hne] at hs
    have hmin0 : mf + mg = 0 := hone_eq _ hmin_ne
    have hmax0 : Mf + Mg = 0 := hone_eq _ hmax_ne
    have hmfMf : mf ≤ Mf := Finset.min'_le _ _ (Finset.max'_mem _ hf)
    have hmgMg : mg ≤ Mg := Finset.min'_le _ _ (Finset.max'_mem _ hg)
    have hfeq : mf = Mf := by omega
    have hgeq : mg = Mg := by omega
    have hfsing : f = AddMonoidAlgebra.single mf (f.coeff mf) := by
      apply AddMonoidAlgebra.coeffEquiv.injective
      ext s
      change f.coeff s = (AddMonoidAlgebra.single mf (f.coeff mf)).coeff s
      rw [AddMonoidAlgebra.coeff_single_apply]
      by_cases hs : mf = s
      · subst hs; simp
      · simp only [hs, ↓reduceIte]
        by_contra hne
        have hmem : s ∈ f.coeff.support := Finsupp.mem_support_iff.mpr hne
        have h1 : mf ≤ s := Finset.min'_le _ s hmem
        have h2 : s ≤ Mf := Finset.le_max' _ s hmem
        exact hs (by omega)
    have hgsing : g = AddMonoidAlgebra.single (-mf) (g.coeff (-mf)) := by
      have hmg' : mg = -mf := by omega
      apply AddMonoidAlgebra.coeffEquiv.injective
      ext s
      change g.coeff s = (AddMonoidAlgebra.single (-mf) (g.coeff (-mf))).coeff s
      rw [AddMonoidAlgebra.coeff_single_apply]
      by_cases hs : -mf = s
      · subst hs; simp
      · simp only [hs, ↓reduceIte]
        by_contra hne
        have hmem : s ∈ g.coeff.support := Finsupp.mem_support_iff.mpr hne
        have h1 : mg ≤ s := Finset.min'_le _ s hmem
        have h2 : s ≤ Mg := Finset.le_max' _ s hmem
        exact hs (by omega)
    have hmul1 : f.coeff mf * g.coeff (-mf) = 1 := by
      have h0 : (f * g).coeff 0 = 1 := by
        rw [hfg]
        change (AddMonoidAlgebra.single (0 : ℤ) (1 : k)).coeff 0 = 1
        simp
      rw [hfsing, hgsing, AddMonoidAlgebra.single_mul_single] at h0
      simpa using h0
    have hmul2 : g.coeff (-mf) * f.coeff mf = 1 := by rw [mul_comm, hmul1]
    exact ⟨⟨f.coeff mf, g.coeff (-mf), hmul1, hmul2⟩, mf, hfsing⟩
  · rintro ⟨c, m, rfl⟩
    refine ⟨⟨AddMonoidAlgebra.single m (c : k), AddMonoidAlgebra.single (-m) ((c⁻¹ : kˣ) : k),
      ?_, ?_⟩, rfl⟩
    · rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, Units.mul_inv]
      rfl
    · rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, Units.inv_mul]
      rfl

private lemma aug_single {M : Type} [AddMonoid M] (m : M) (r : k) :
    aug k M (AddMonoidAlgebra.single m r) = r := by
  unfold aug
  rw [← mul_one r, ← AddMonoidAlgebra.smul_single', map_smul]
  simp only [AddMonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one]

private lemma single_one_injective {M : Type} [AddMonoid M] {m₁ m₂ : M}
    (h : AddMonoidAlgebra.single m₁ (1 : k) = AddMonoidAlgebra.single m₂ (1 : k)) :
    m₁ = m₂ := by
  classical
  have h0 : (AddMonoidAlgebra.single m₁ (1 : k)).coeff m₁ =
      (AddMonoidAlgebra.single m₂ (1 : k)).coeff m₁ := by rw [h]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ↓reduceIte] at h0
  by_contra hne
  rw [if_neg (Ne.symm hne)] at h0
  exact one_ne_zero h0

private noncomputable def cocharHom {n : ℕ} (a : Fin n → ℤ) :
    AddMonoidAlgebra k (Fin n → ℤ) →ₐ[k] AddMonoidAlgebra k ℤ :=
  AddMonoidAlgebra.lift k (AddMonoidAlgebra k ℤ) (Fin n → ℤ)
    { toFun := fun v => AddMonoidAlgebra.single (∑ i : Fin n, Multiplicative.toAdd v i * a i) (1 : k)
      map_one' := by
        simp [toAdd_one]
        rfl
      map_mul' := fun v w => by
        rw [AddMonoidAlgebra.single_mul_single, mul_one]
        congr 1
        simp only [toAdd_mul, Pi.add_apply, add_mul, Finset.sum_add_distrib] }

omit [IsDomain k] in
private lemma cocharHom_single {n : ℕ} (a : Fin n → ℤ) (v : Fin n → ℤ) :
    cocharHom (k := k) a (AddMonoidAlgebra.single v (1 : k)) =
      AddMonoidAlgebra.single (∑ i : Fin n, v i * a i) (1 : k) := by
  unfold cocharHom
  simp [AddMonoidAlgebra.lift_single]

private lemma cocharHom_pointed {n : ℕ} (a : Fin n → ℤ) :
    (aug k ℤ).comp (cocharHom (k := k) a) = aug k (Fin n → ℤ) := by
  apply AddMonoidAlgebra.algHom_ext
  · intro v
    simp only [AlgHom.comp_apply, cocharHom_single, aug_single]
  · ext

private lemma cocharHom_gen {n : ℕ} (a : Fin n → ℤ) (i : Fin n) :
    cocharHom (k := k) a (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : k)) =
      AddMonoidAlgebra.single (a i) (1 : k) := by
  rw [cocharHom_single]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma exists_exp_of_pointed {n : ℕ}
    (φ : AddMonoidAlgebra k (Fin n → ℤ) →ₐ[k] AddMonoidAlgebra k ℤ)
    (hφ : (aug k ℤ).comp φ = aug k (Fin n → ℤ)) (i : Fin n) :
    ∃ m : ℤ, φ (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : k)) =
      AddMonoidAlgebra.single m (1 : k) := by
  let ei : Fin n → ℤ := Pi.single i (1 : ℤ)
  have hu : IsUnit (AddMonoidAlgebra.single ei (1 : k)) := by
    refine ⟨⟨AddMonoidAlgebra.single ei 1,
      AddMonoidAlgebra.single (-ei) 1, ?_, ?_⟩, rfl⟩
    · rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]; rfl
    · rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]; rfl
  have hφu : IsUnit (φ (AddMonoidAlgebra.single ei (1 : k))) := hu.map φ
  rcases (isUnit_iff_single _).mp hφu with ⟨c, m, hm⟩
  have haug : (c : k) = 1 := by
    have h1 := congr_fun (congr_arg DFunLike.coe hφ) (AddMonoidAlgebra.single ei 1)
    simp only [AlgHom.comp_apply, hm, aug_single] at h1
    exact h1
  exact ⟨m, by rw [hm, haug]⟩

private lemma pointed_eq_cocharHom {n : ℕ}
    (φ : AddMonoidAlgebra k (Fin n → ℤ) →ₐ[k] AddMonoidAlgebra k ℤ)
    (a : Fin n → ℤ)
    (hgen : ∀ i : Fin n, φ (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : k)) =
      AddMonoidAlgebra.single (a i) (1 : k)) :
    φ = cocharHom (k := k) a := by
  have hneg : ∀ i : Fin n,
      φ (AddMonoidAlgebra.single (-(Pi.single i (1 : ℤ) : Fin n → ℤ)) (1 : k)) =
        AddMonoidAlgebra.single (-a i) (1 : k) := by
    intro i
    let ei : Fin n → ℤ := Pi.single i (1 : ℤ)
    have hmul : φ (AddMonoidAlgebra.single ei (1 : k)) *
        φ (AddMonoidAlgebra.single (-ei) (1 : k)) = 1 := by
      rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]
      exact map_one φ
    rw [hgen i] at hmul
    have hmul' : AddMonoidAlgebra.single (-a i) (1 : k) *
        (AddMonoidAlgebra.single (a i) (1 : k) *
          φ (AddMonoidAlgebra.single (-ei) (1 : k))) =
        AddMonoidAlgebra.single (-a i) (1 : k) := by
      rw [hmul, mul_one]
    rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one] at hmul'
    have h1 : AddMonoidAlgebra.single (0 : ℤ) (1 : k) = 1 := rfl
    rw [h1, one_mul] at hmul'
    exact hmul'
  have hzsmul : ∀ (i : Fin n) (c : ℤ),
      φ (AddMonoidAlgebra.single (c • (Pi.single i (1 : ℤ) : Fin n → ℤ)) (1 : k)) =
        AddMonoidAlgebra.single (c * a i) (1 : k) := by
    intro i c
    let ei : Fin n → ℤ := Pi.single i (1 : ℤ)
    induction c using Int.induction_on with
    | zero =>
      simp only [zero_smul, zero_mul]
      exact map_one φ
    | succ d hd =>
      have hadd : ((d : ℤ) + 1) • ei = (d : ℤ) • ei + ei := by
        rw [add_smul, one_smul]
      change φ (AddMonoidAlgebra.single (((d : ℤ) + 1) • ei) 1) = _
      rw [hadd, ← mul_one (1 : k), ← AddMonoidAlgebra.single_mul_single, map_mul, hd, hgen i,
        AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1
      ring
    | pred d hd =>
      have hsub : (-(d : ℤ) - 1) • ei = (-(d : ℤ)) • ei + (-ei) := by
        rw [sub_eq_add_neg, add_smul, neg_one_smul]
      change φ (AddMonoidAlgebra.single ((-(d : ℤ) - 1) • ei) 1) = _
      rw [hsub, ← mul_one (1 : k), ← AddMonoidAlgebra.single_mul_single, map_mul, hd, hneg i,
        AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1
      ring
  have hsum : ∀ (s : Finset (Fin n)) (v : Fin n → ℤ),
      φ (AddMonoidAlgebra.single (∑ i ∈ s, v i • (Pi.single i (1 : ℤ) : Fin n → ℤ)) (1 : k)) =
        AddMonoidAlgebra.single (∑ i ∈ s, v i * a i) (1 : k) := by
    classical
    intro s v
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact map_one φ
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← mul_one (1 : k),
        ← AddMonoidAlgebra.single_mul_single, map_mul, hzsmul i (v i), ih,
        AddMonoidAlgebra.single_mul_single, mul_one]
  apply AddMonoidAlgebra.algHom_ext
  · intro v
    have hv : v = ∑ i : Fin n, v i • (Pi.single i (1 : ℤ) : Fin n → ℤ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [cocharHom_single]
    conv_lhs => rw [hv]
    exact hsum Finset.univ v
  · ext

end Cocharacters

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_369971.main := by
  intro k _ _ n
  refine ⟨OMA_Helpers.isUnit_iff_single, ?_⟩
  let toFun : (Fin n → ℤ) →
      {φ : AddMonoidAlgebra k (Fin n → ℤ) →ₐ[k] AddMonoidAlgebra k ℤ //
        (aug k ℤ).comp φ = aug k (Fin n → ℤ)} :=
    fun a => ⟨OMA_Helpers.cocharHom a, OMA_Helpers.cocharHom_pointed a⟩
  let invFun : {φ : AddMonoidAlgebra k (Fin n → ℤ) →ₐ[k] AddMonoidAlgebra k ℤ //
        (aug k ℤ).comp φ = aug k (Fin n → ℤ)} → (Fin n → ℤ) :=
    fun φ i => Classical.choose (OMA_Helpers.exists_exp_of_pointed φ.1 φ.2 i)
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := fun a => by
      ext i
      have h1 := Classical.choose_spec (OMA_Helpers.exists_exp_of_pointed (toFun a).1 (toFun a).2 i)
      have h2 := OMA_Helpers.cocharHom_gen (k := k) a i
      exact OMA_Helpers.single_one_injective (h1.symm.trans h2)
    right_inv := fun ⟨φ, hφ⟩ => by
      apply Subtype.ext
      symm
      exact OMA_Helpers.pointed_eq_cocharHom φ (invFun ⟨φ, hφ⟩) fun i =>
        Classical.choose_spec (OMA_Helpers.exists_exp_of_pointed φ hφ i)
  }, fun a i => OMA_Helpers.cocharHom_gen (k := k) a i⟩

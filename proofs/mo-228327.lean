import OMAStatements.S_mo_228327
import Mathlib

open OMA.S_mo_228327

section Helpers

variable {k : Type*} [Field k]

private lemma mon_mul (a₁ : ℤ) (b₁ : ℕ) (a₂ : ℤ) (b₂ : ℕ) :
    mon k a₁ b₁ * mon k a₂ b₂ = mon k (a₁ + a₂) (b₁ + b₂) := by
  simp [mon, AddMonoidAlgebra.single_mul_single]

private lemma mon_zero : mon k 0 0 = 1 := rfl

private lemma mon_pow (a : ℤ) (b : ℕ) (n : ℕ) :
    mon k a b ^ n = mon k (n * a) (n * b) := by
  induction n with
  | zero => simp [mon_zero]
  | succ n ih =>
    rw [pow_succ, ih, mon_mul]
    congr 1 <;> push_cast <;> ring

private lemma single_eq_smul_mon (a : ℤ) (b : ℕ) (c : k) :
    AddMonoidAlgebra.single (a, b) c = c • mon k a b := by
  simp [mon]

private lemma coeff_support_mul {f g : OverlapRing k} {p : ℤ × ℕ}
    (hp : p ∈ (f * g).coeff.support) :
    ∃ x ∈ f.coeff.support, ∃ y ∈ g.coeff.support, x + y = p := by
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul, Finsupp.sum] at hp
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  rw [Finsupp.sum] at hne
  obtain ⟨y, hy, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  by_cases heq : x + y = p
  · exact ⟨x, hx, y, hy, heq⟩
  · simp [heq] at hne2

private lemma coeff_support_add {f g : OverlapRing k} {p : ℤ × ℕ}
    (hp : p ∈ (f + g).coeff.support) :
    p ∈ f.coeff.support ∨ p ∈ g.coeff.support := by
  have : p ∈ (f.coeff + g.coeff).support := by simpa [AddMonoidAlgebra.coeff_add] using hp
  exact Finset.mem_union.mp (Finsupp.support_add this)

private lemma eq_sum_support_mon (f : OverlapRing k) :
    f = ∑ p ∈ f.coeff.support, f.coeff p • mon k p.1 p.2 := by
  apply AddMonoidAlgebra.coeffEquiv.injective
  change f.coeff = (∑ p ∈ f.coeff.support, f.coeff p • mon k p.1 p.2).coeff
  have hrhs : (∑ p ∈ f.coeff.support, f.coeff p • mon k p.1 p.2).coeff =
      ∑ p ∈ f.coeff.support, Finsupp.single p (f.coeff p) := by
    rw [AddMonoidAlgebra.coeff_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [AddMonoidAlgebra.coeff_smul, mon, AddMonoidAlgebra.coeff_single, Finsupp.smul_single,
      smul_eq_mul, mul_one]
  rw [hrhs]
  exact (Finsupp.sum_single f.coeff).symm

private noncomputable def chart0Aux (k : Type*) [Field k] : Subalgebra k (OverlapRing k) where
  carrier := {f | ∀ p ∈ f.coeff.support, p.1 ≤ 0}
  mul_mem' {f g} hf hg p hp := by
    rcases coeff_support_mul hp with ⟨x, hx, y, hy, rfl⟩
    exact add_nonpos (hf x hx) (hg y hy)
  one_mem' p hp := by
    have h : p ∈ (Finsupp.single ((0 : ℤ), (0 : ℕ)) (1 : k)).support := hp
    have h0 := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
    simp [h0]
  add_mem' {f g} hf hg p hp := by
    rcases coeff_support_add hp with h | h
    · exact hf p h
    · exact hg p h
  zero_mem' p hp := by
    change p ∈ (0 : (ℤ × ℕ) →₀ k).support at hp
    simp at hp
  algebraMap_mem' c p hp := by
    rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.coeff_smul] at hp
    have h1 : p ∈ (1 : OverlapRing k).coeff.support :=
      Finsupp.mem_support_iff.mpr (by
        intro hz
        rw [Finsupp.mem_support_iff, Finsupp.smul_apply, smul_eq_mul, hz, mul_zero] at hp
        exact hp rfl)
    have h0 := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
    simp [h0]

private lemma chart0_mem_iff {f : OverlapRing k} :
    f ∈ chart0 k ↔ ∀ p ∈ f.coeff.support, p.1 ≤ 0 := by
  constructor
  · intro hf
    have hle : chart0 k ≤ chart0Aux k := by
      refine Algebra.adjoin_le ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> intro p hp
      · have h : p ∈ (Finsupp.single ((-1 : ℤ), (0 : ℕ)) (1 : k)).support := by
          simpa [mon, AddMonoidAlgebra.coeff_single] using hp
        simp [Finset.mem_singleton.mp (Finsupp.support_single_subset h)]
      · have h : p ∈ (Finsupp.single ((0 : ℤ), (1 : ℕ)) (1 : k)).support := by
          simpa [mon, AddMonoidAlgebra.coeff_single] using hp
        simp [Finset.mem_singleton.mp (Finsupp.support_single_subset h)]
    exact hle hf
  · intro hf
    rw [eq_sum_support_mon f]
    refine Subalgebra.sum_mem _ fun p hp => Subalgebra.smul_mem _ ?_ _
    have hneg : p.1 ≤ 0 := hf p hp
    have hm : mon k p.1 p.2 = mon k (-1) 0 ^ (-p.1).toNat * mon k 0 1 ^ p.2 := by
      rw [mon_pow, mon_pow, mon_mul]
      congr 1 <;> omega
    rw [hm]
    refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ?_ _) (Subalgebra.pow_mem _ ?_ _)
    · exact Algebra.subset_adjoin (by simp)
    · exact Algebra.subset_adjoin (by simp)

private noncomputable def chart1Aux (k : Type*) [Field k] : Subalgebra k (OverlapRing k) where
  carrier := {f | ∀ p ∈ f.coeff.support, (p.2 : ℤ) ≤ p.1}
  mul_mem' {f g} hf hg p hp := by
    rcases coeff_support_mul hp with ⟨x, hx, y, hy, rfl⟩
    have h1 := hf x hx
    have h2 := hg y hy
    change ((x.2 + y.2 : ℕ) : ℤ) ≤ x.1 + y.1
    push_cast
    omega
  one_mem' p hp := by
    have h : p ∈ (Finsupp.single ((0 : ℤ), (0 : ℕ)) (1 : k)).support := hp
    have h0 := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
    simp [h0]
  add_mem' {f g} hf hg p hp := by
    rcases coeff_support_add hp with h | h
    · exact hf p h
    · exact hg p h
  zero_mem' p hp := by
    change p ∈ (0 : (ℤ × ℕ) →₀ k).support at hp
    simp at hp
  algebraMap_mem' c p hp := by
    rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.coeff_smul] at hp
    have h1 : p ∈ (1 : OverlapRing k).coeff.support :=
      Finsupp.mem_support_iff.mpr (by
        intro hz
        rw [Finsupp.mem_support_iff, Finsupp.smul_apply, smul_eq_mul, hz, mul_zero] at hp
        exact hp rfl)
    have h0 := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
    simp [h0]

private lemma chart1_mem_iff {f : OverlapRing k} :
    f ∈ chart1 k ↔ ∀ p ∈ f.coeff.support, (p.2 : ℤ) ≤ p.1 := by
  constructor
  · intro hf
    have hle : chart1 k ≤ chart1Aux k := by
      refine Algebra.adjoin_le ?_
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> intro p hp
      · have h : p ∈ (Finsupp.single ((1 : ℤ), (0 : ℕ)) (1 : k)).support := by
          simpa [mon, AddMonoidAlgebra.coeff_single] using hp
        simp [Finset.mem_singleton.mp (Finsupp.support_single_subset h)]
      · have h : p ∈ (Finsupp.single ((1 : ℤ), (1 : ℕ)) (1 : k)).support := by
          simpa [mon, AddMonoidAlgebra.coeff_single] using hp
        simp [Finset.mem_singleton.mp (Finsupp.support_single_subset h)]
    exact hle hf
  · intro hf
    rw [eq_sum_support_mon f]
    refine Subalgebra.sum_mem _ fun p hp => Subalgebra.smul_mem _ ?_ _
    have hle : (p.2 : ℤ) ≤ p.1 := hf p hp
    have hm : mon k p.1 p.2 = mon k 1 0 ^ (p.1 - p.2).toNat * mon k 1 1 ^ p.2 := by
      rw [mon_pow, mon_pow, mon_mul]
      congr 1 <;> omega
    rw [hm]
    refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ?_ _) (Subalgebra.pow_mem _ ?_ _)
    · exact Algebra.subset_adjoin (by simp)
    · exact Algebra.subset_adjoin (by simp)

private lemma h0_eq_bot (k : Type*) [Field k] : chart0 k ⊓ chart1 k = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  rcases hf with ⟨h0, h1⟩
  have hsupp : ∀ p ∈ f.coeff.support, p = (0, 0) := by
    intro p hp
    have a0 := (chart0_mem_iff (k := k)).mp h0 p hp
    have a1 := (chart1_mem_iff (k := k)).mp h1 p hp
    ext <;> omega
  have heq : f = algebraMap k (OverlapRing k) (f.coeff (0, 0)) := by
    apply AddMonoidAlgebra.coeffEquiv.injective
    change f.coeff = (algebraMap k (OverlapRing k) (f.coeff (0, 0))).coeff
    ext p
    by_cases hp : p = (0, 0)
    · subst hp
      rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.coeff_smul]
      change f.coeff (0, 0) = f.coeff (0, 0) * (Finsupp.single ((0 : ℤ), (0 : ℕ)) (1 : k)) (0, 0)
      simp
    · have hnp : p ∉ f.coeff.support := fun hm => hp (hsupp p hm)
      rw [Finsupp.notMem_support_iff.mp hnp]
      rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.coeff_smul]
      change 0 = f.coeff (0, 0) * (Finsupp.single ((0 : ℤ), (0 : ℕ)) (1 : k)) p
      rw [Finsupp.single_eq_of_ne hp, mul_zero]
  rw [heq]
  exact Subalgebra.algebraMap_mem _ _

private lemma cechBdry_coeff_eq_zero {f : OverlapRing k} (hf : f ∈ cechBdry k)
    {a : ℤ} {b : ℕ} (ha : 0 < a) (hab : a < b) : f.coeff (a, b) = 0 := by
  rcases Submodule.mem_sup.mp hf with ⟨f0, hf0, f1, hf1, rfl⟩
  have h0 : f0.coeff (a, b) = 0 := by
    by_contra hne
    have := chart0_mem_iff.mp hf0 (a, b) (Finsupp.mem_support_iff.mpr hne)
    omega
  have h1 : f1.coeff (a, b) = 0 := by
    by_contra hne
    have := chart1_mem_iff.mp hf1 (a, b) (Finsupp.mem_support_iff.mpr hne)
    omega
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h0, h1, add_zero]

private lemma cechH1_nontrivial (k : Type*) [Field k] : Nontrivial (CechH1 k) := by
  refine ⟨⟨Submodule.Quotient.mk (mon k 1 2), 0, ?_⟩⟩
  intro h
  have hmem : mon k 1 2 ∈ cechBdry k := (Submodule.Quotient.mk_eq_zero _).mp h
  have hz := cechBdry_coeff_eq_zero hmem (a := 1) (b := 2) (by omega) (by omega)
  simp [mon, AddMonoidAlgebra.coeff_single] at hz

private lemma cechH1_not_finite (k : Type*) [Field k] : ¬ Module.Finite k (CechH1 k) := by
  let v : ℕ → CechH1 k := fun n => Submodule.Quotient.mk (mon k 1 (n + 2))
  have hli : LinearIndependent k v := by
    rw [linearIndependent_iff']
    intro s g hg j hj
    have hmk : Submodule.Quotient.mk (p := cechBdry k) (∑ i ∈ s, g i • mon k 1 (i + 2)) = 0 := by
      change (cechBdry k).mkQ (∑ i ∈ s, g i • mon k 1 (i + 2)) = 0
      rw [map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => map_smul _ _ _) hg
    have hmem : (∑ i ∈ s, g i • mon k 1 (i + 2)) ∈ cechBdry k :=
      (Submodule.Quotient.mk_eq_zero _).mp hmk
    have hz := cechBdry_coeff_eq_zero hmem (a := 1) (b := j + 2) (by omega) (by omega)
    have hval : (∑ i ∈ s, g i • mon k 1 (i + 2)).coeff (1, j + 2) = g j := by
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single j]
      · simp [mon, AddMonoidAlgebra.coeff_single]
      · intro i _ hij
        have hne : ((1 : ℤ), j + 2) ≠ (1, i + 2) := by
          intro heq
          apply hij
          have := congr_arg Prod.snd heq
          omega
        simp only [mon, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single,
          Finsupp.smul_single, smul_eq_mul, mul_one]
        exact Finsupp.single_eq_of_ne hne
      · intro hnj; exact absurd hj hnj
    rw [hval] at hz
    exact hz
  intro hfin
  have : Module.Finite k (CechH1 k) := hfin
  have hli_fin : LinearIndependent k (v ∘ (Fin.val : Fin (Module.finrank k (CechH1 k) + 1) → ℕ)) :=
    hli.comp Fin.val Fin.val_injective
  have hle := hli_fin.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

private lemma lex_lt_iff (p q : ℤ × ℕ) :
    toLex p < toLex q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  rw [Prod.Lex.lt_iff]
  simp

private lemma lex_le_iff (p q : ℤ × ℕ) :
    toLex p ≤ toLex q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2) := by
  rw [Prod.Lex.le_iff]
  simp

private lemma lex_add_lt_add_of_lt_of_le {p₁ p₂ q₁ q₂ : ℤ × ℕ}
    (hp : toLex p₁ < toLex p₂) (hq : toLex q₁ ≤ toLex q₂) :
    toLex (p₁ + q₁) < toLex (p₂ + q₂) := by
  rw [lex_lt_iff] at hp ⊢
  rw [lex_le_iff] at hq
  change p₁.1 + q₁.1 < p₂.1 + q₂.1 ∨ (p₁.1 + q₁.1 = p₂.1 + q₂.1 ∧ p₁.2 + q₁.2 < p₂.2 + q₂.2)
  rcases hp with h | ⟨he, h2⟩ <;> rcases hq with g | ⟨ge, g2⟩ <;> omega

private lemma lex_add_lt_add_of_le_of_lt {p₁ p₂ q₁ q₂ : ℤ × ℕ}
    (hp : toLex p₁ ≤ toLex p₂) (hq : toLex q₁ < toLex q₂) :
    toLex (p₁ + q₁) < toLex (p₂ + q₂) := by
  have := lex_add_lt_add_of_lt_of_le hq hp
  simpa [add_comm] using this

private lemma coeff_mul_eq_of_unique (f g : OverlapRing k) (p q : ℤ × ℕ)
    (hp : p ∈ f.coeff.support) (hq : q ∈ g.coeff.support)
    (huniq : ∀ x ∈ f.coeff.support, ∀ y ∈ g.coeff.support, x + y = p + q → x = p ∧ y = q) :
    (f * g).coeff (p + q) = f.coeff p * g.coeff q := by
  rw [AddMonoidAlgebra.coeff_mul]
  rw [Finsupp.sum, Finset.sum_eq_single p]
  · rw [Finsupp.sum, Finset.sum_eq_single q]
    · simp
    · intro y hy hyq
      have hne : p + y ≠ p + q := fun he => hyq (huniq p hp y hy he).2
      simp [hne]
    · intro hnq; exact absurd hq hnq
  · intro x hx hxp
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun y hy => ?_
    have hne : x + y ≠ p + q := fun he => hxp (huniq x hx y hy he).1
    simp [hne]
  · intro hnp; exact absurd hp hnp

private lemma isUnit_overlap_iff (v : (OverlapRing k)ˣ) :
    ∃ (m : ℤ) (c : kˣ), (v : OverlapRing k) = AddMonoidAlgebra.single (m, 0) (c : k) := by
  let f : OverlapRing k := v.val
  let g : OverlapRing k := (v⁻¹ : (OverlapRing k)ˣ).val
  have hfg : f * g = AddMonoidAlgebra.single ((0 : ℤ), (0 : ℕ)) (1 : k) := v.mul_inv
  have hf_ne : f.coeff ≠ 0 := by
    intro h
    have h0 : f = 0 := AddMonoidAlgebra.coeffEquiv.injective h
    rw [h0, zero_mul] at hfg
    have := congr_arg (fun r : OverlapRing k => r.coeff (0, 0)) hfg
    simp [AddMonoidAlgebra.coeff_single] at this
  have hg_ne : g.coeff ≠ 0 := by
    intro h
    have h0 : g = 0 := AddMonoidAlgebra.coeffEquiv.injective h
    rw [h0, mul_zero] at hfg
    have := congr_arg (fun r : OverlapRing k => r.coeff (0, 0)) hfg
    simp [AddMonoidAlgebra.coeff_single] at this
  have sf_ne : (f.coeff.support.image toLex).Nonempty := (Finsupp.support_nonempty_iff.mpr hf_ne).image _
  have sg_ne : (g.coeff.support.image toLex).Nonempty := (Finsupp.support_nonempty_iff.mpr hg_ne).image _
  let p₁ : ℤ × ℕ := ofLex ((f.coeff.support.image toLex).min' sf_ne)
  let p₂ : ℤ × ℕ := ofLex ((f.coeff.support.image toLex).max' sf_ne)
  let q₁ : ℤ × ℕ := ofLex ((g.coeff.support.image toLex).min' sg_ne)
  let q₂ : ℤ × ℕ := ofLex ((g.coeff.support.image toLex).max' sg_ne)
  have hp₁_mem : p₁ ∈ f.coeff.support := by
    rcases Finset.mem_image.mp (Finset.min'_mem (f.coeff.support.image toLex) sf_ne) with ⟨x, hx, hxe⟩
    have : p₁ = x := by change ofLex _ = x; rw [← hxe]; rfl
    rwa [this]
  have hp₂_mem : p₂ ∈ f.coeff.support := by
    rcases Finset.mem_image.mp (Finset.max'_mem (f.coeff.support.image toLex) sf_ne) with ⟨x, hx, hxe⟩
    have : p₂ = x := by change ofLex _ = x; rw [← hxe]; rfl
    rwa [this]
  have hq₁_mem : q₁ ∈ g.coeff.support := by
    rcases Finset.mem_image.mp (Finset.min'_mem (g.coeff.support.image toLex) sg_ne) with ⟨x, hx, hxe⟩
    have : q₁ = x := by change ofLex _ = x; rw [← hxe]; rfl
    rwa [this]
  have hq₂_mem : q₂ ∈ g.coeff.support := by
    rcases Finset.mem_image.mp (Finset.max'_mem (g.coeff.support.image toLex) sg_ne) with ⟨x, hx, hxe⟩
    have : q₂ = x := by change ofLex _ = x; rw [← hxe]; rfl
    rwa [this]
  have hp₁_le : ∀ x ∈ f.coeff.support, toLex p₁ ≤ toLex x := fun x hx =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)
  have hp₂_ge : ∀ x ∈ f.coeff.support, toLex x ≤ toLex p₂ := fun x hx =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hx)
  have hq₁_le : ∀ y ∈ g.coeff.support, toLex q₁ ≤ toLex y := fun y hy =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hy)
  have hq₂_ge : ∀ y ∈ g.coeff.support, toLex y ≤ toLex q₂ := fun y hy =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hy)
  have hmin_val : (f * g).coeff (p₁ + q₁) = f.coeff p₁ * g.coeff q₁ := by
    refine coeff_mul_eq_of_unique f g p₁ q₁ hp₁_mem hq₁_mem ?_
    intro x hx y hy hxy
    have hpx := hp₁_le x hx
    have hqy := hq₁_le y hy
    constructor
    · by_contra hne
      have hlt : toLex p₁ < toLex x := lt_of_le_of_ne hpx (fun h => hne (congr_arg ofLex h).symm)
      have := lex_add_lt_add_of_lt_of_le hlt hqy
      rw [hxy] at this
      exact lt_irrefl _ this
    · by_contra hne
      have hlt : toLex q₁ < toLex y := lt_of_le_of_ne hqy (fun h => hne (congr_arg ofLex h).symm)
      have := lex_add_lt_add_of_le_of_lt hpx hlt
      rw [hxy] at this
      exact lt_irrefl _ this
  have hmax_val : (f * g).coeff (p₂ + q₂) = f.coeff p₂ * g.coeff q₂ := by
    refine coeff_mul_eq_of_unique f g p₂ q₂ hp₂_mem hq₂_mem ?_
    intro x hx y hy hxy
    have hpx := hp₂_ge x hx
    have hqy := hq₂_ge y hy
    constructor
    · by_contra hne
      have hlt : toLex x < toLex p₂ := lt_of_le_of_ne hpx (fun h => hne (congr_arg ofLex h))
      have := lex_add_lt_add_of_lt_of_le hlt hqy
      rw [hxy] at this
      exact lt_irrefl _ this
    · by_contra hne
      have hlt : toLex y < toLex q₂ := lt_of_le_of_ne hqy (fun h => hne (congr_arg ofLex h))
      have := lex_add_lt_add_of_le_of_lt hpx hlt
      rw [hxy] at this
      exact lt_irrefl _ this
  have hmin_ne : (f * g).coeff (p₁ + q₁) ≠ 0 := by
    rw [hmin_val]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hp₁_mem) (Finsupp.mem_support_iff.mp hq₁_mem)
  have hmax_ne : (f * g).coeff (p₂ + q₂) ≠ 0 := by
    rw [hmax_val]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hp₂_mem) (Finsupp.mem_support_iff.mp hq₂_mem)
  have hmin_eq0 : p₁ + q₁ = (0, 0) := by
    rw [hfg, AddMonoidAlgebra.coeff_single] at hmin_ne
    by_contra hne
    exact hmin_ne (Finsupp.single_eq_of_ne hne)
  have hmax_eq0 : p₂ + q₂ = (0, 0) := by
    rw [hfg, AddMonoidAlgebra.coeff_single] at hmax_ne
    by_contra hne
    exact hmax_ne (Finsupp.single_eq_of_ne hne)
  have hp_eq : p₁ = p₂ := by
    have h1 := hp₁_le p₂ hp₂_mem
    have h2 := hq₁_le q₂ hq₂_mem
    by_contra hne
    have hlt : toLex p₁ < toLex p₂ := lt_of_le_of_ne h1 (fun h => hne (congr_arg ofLex h))
    have := lex_add_lt_add_of_lt_of_le hlt h2
    rw [hmin_eq0, hmax_eq0] at this
    exact lt_irrefl _ this
  have hp1_snd : p₁.2 = 0 := by
    have hsum2 : p₁.2 + q₁.2 = 0 := congr_arg Prod.snd hmin_eq0
    omega
  have hp_pair : p₁ = (p₁.1, 0) := Prod.ext rfl hp1_snd
  have hf_eq : f = AddMonoidAlgebra.single (p₁.1, 0) (f.coeff p₁) := by
    apply AddMonoidAlgebra.coeffEquiv.injective
    change f.coeff = (AddMonoidAlgebra.single (p₁.1, 0) (f.coeff p₁)).coeff
    rw [AddMonoidAlgebra.coeff_single]
    ext x
    by_cases hx : x = p₁
    · subst hx; rw [← hp_pair]; simp
    · have hnx : x ∉ f.coeff.support := by
        intro hm
        have h1 := hp₁_le x hm
        have h2 := hp₂_ge x hm
        rw [← hp_eq] at h2
        exact hx (congr_arg ofLex (le_antisymm h2 h1))
      rw [Finsupp.notMem_support_iff.mp hnx, ← hp_pair, Finsupp.single_eq_of_ne hx]
  have hc_ne : f.coeff p₁ ≠ 0 := Finsupp.mem_support_iff.mp hp₁_mem
  exact ⟨p₁.1, Units.mk0 (f.coeff p₁) hc_ne, hf_eq⟩

private lemma single_unit_eq_inj {c₁ c₂ : kˣ} {m₁ m₂ : ℤ}
    (h : (AddMonoidAlgebra.single (m₁, (0 : ℕ)) (c₁ : k) : OverlapRing k) =
         AddMonoidAlgebra.single (m₂, (0 : ℕ)) (c₂ : k)) : m₁ = m₂ := by
  by_contra hne
  have h1 := congr_arg (fun r : OverlapRing k => r.coeff (m₁, (0 : ℕ))) h
  have hpne : (m₁, (0 : ℕ)) ≠ (m₂, (0 : ℕ)) := fun he => hne (congr_arg Prod.fst he)
  rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hpne] at h1
  exact c₁.ne_zero h1

private noncomputable def degFun (v : (OverlapRing k)ˣ) : ℤ :=
  Classical.choose (isUnit_overlap_iff v)

private lemma degFun_spec (v : (OverlapRing k)ˣ) :
    ∃ c : kˣ, (v : OverlapRing k) = AddMonoidAlgebra.single (degFun v, 0) (c : k) :=
  Classical.choose_spec (isUnit_overlap_iff v)

private lemma degFun_eq_of_eq {v : (OverlapRing k)ˣ} {c : kˣ} {m : ℤ}
    (h : (v : OverlapRing k) = AddMonoidAlgebra.single (m, 0) (c : k)) : degFun v = m := by
  rcases degFun_spec v with ⟨c', hc'⟩
  exact single_unit_eq_inj (hc'.symm.trans h)

private noncomputable def degHom (k : Type*) [Field k] :
    (OverlapRing k)ˣ →* Multiplicative ℤ where
  toFun v := Multiplicative.ofAdd (degFun v)
  map_one' := by
    have h : degFun (1 : (OverlapRing k)ˣ) = 0 :=
      degFun_eq_of_eq (c := 1) (m := 0) rfl
    simp [h]
  map_mul' u v := by
    rcases degFun_spec u with ⟨cu, hcu⟩
    rcases degFun_spec v with ⟨cv, hcv⟩
    have hm : ((u * v : (OverlapRing k)ˣ) : OverlapRing k) =
        AddMonoidAlgebra.single (degFun u + degFun v, 0) ((cu * cv : kˣ) : k) := by
      change (u : OverlapRing k) * (v : OverlapRing k) = _
      rw [hcu, hcv, AddMonoidAlgebra.single_mul_single]
      simp
    have h := degFun_eq_of_eq hm
    simp [h, ofAdd_add]

private noncomputable def tUnit (k : Type*) [Field k] (m : ℤ) : (OverlapRing k)ˣ where
  val := AddMonoidAlgebra.single (m, 0) 1
  inv := AddMonoidAlgebra.single (-m, 0) 1
  val_inv := by simp [AddMonoidAlgebra.single_mul_single]; rfl
  inv_val := by simp [AddMonoidAlgebra.single_mul_single]; rfl

private lemma degHom_surjective (k : Type*) [Field k] :
    Function.Surjective (degHom k) := by
  intro y
  let m : ℤ := Multiplicative.toAdd y
  refine ⟨tUnit k m, ?_⟩
  have h : degFun (tUnit k m) = m :=
    degFun_eq_of_eq (c := 1) (m := m) rfl
  change Multiplicative.ofAdd (degFun (tUnit k m)) = y
  rw [h]; exact ofAdd_toAdd y

private lemma inv_val_eq {v : (OverlapRing k)ˣ} {c : kˣ} {m : ℤ}
    (hc : (v : OverlapRing k) = AddMonoidAlgebra.single (m, 0) (c : k)) :
    ((v⁻¹ : (OverlapRing k)ˣ) : OverlapRing k) =
      AddMonoidAlgebra.single (-m, 0) ((c⁻¹ : kˣ) : k) := by
  have hmul : (v : OverlapRing k) * AddMonoidAlgebra.single (-m, 0) ((c⁻¹ : kˣ) : k) = 1 := by
    rw [hc, AddMonoidAlgebra.single_mul_single]; simp; rfl
  calc ((v⁻¹ : (OverlapRing k)ˣ) : OverlapRing k)
      = ((v⁻¹ : (OverlapRing k)ˣ) : OverlapRing k) * 1 := (mul_one _).symm
    _ = ((v⁻¹ : (OverlapRing k)ˣ) : OverlapRing k) * ((v : OverlapRing k) * AddMonoidAlgebra.single (-m, 0) ((c⁻¹ : kˣ) : k)) := by rw [← hmul]
    _ = (((v⁻¹ : (OverlapRing k)ˣ) : OverlapRing k) * (v : OverlapRing k)) * AddMonoidAlgebra.single (-m, 0) ((c⁻¹ : kˣ) : k) := (mul_assoc _ _ _).symm
    _ = 1 * AddMonoidAlgebra.single (-m, 0) ((c⁻¹ : kˣ) : k) := by rw [v.inv_mul]
    _ = AddMonoidAlgebra.single (-m, 0) ((c⁻¹ : kˣ) : k) := one_mul _

private lemma degHom_ker_eq (k : Type*) [Field k] :
    (degHom k).ker = subalgebraUnits (chart0 k) ⊔ subalgebraUnits (chart1 k) := by
  apply le_antisymm
  · intro v hv
    have hd : degFun v = 0 := by
      have : Multiplicative.ofAdd (degFun v) = 1 := hv
      exact congr_arg Multiplicative.toAdd this
    rcases degFun_spec v with ⟨c, hc⟩
    rw [hd] at hc
    have hvi := inv_val_eq hc
    have hv0 : v ∈ subalgebraUnits (chart0 k) := by
      refine ⟨?_, ?_⟩
      · rw [hc, chart0_mem_iff]; intro p hp
        have h : p ∈ (Finsupp.single ((0 : ℤ), (0 : ℕ)) (c : k)).support := by
          simpa [AddMonoidAlgebra.coeff_single] using hp
        simp [Finset.mem_singleton.mp (Finsupp.support_single_subset h)]
      · rw [hvi, chart0_mem_iff]; intro p hp
        have h : p ∈ (Finsupp.single (-(0 : ℤ), (0 : ℕ)) ((c⁻¹ : kˣ) : k)).support := by
          simpa [AddMonoidAlgebra.coeff_single] using hp
        simp [Finset.mem_singleton.mp (Finsupp.support_single_subset h)]
    exact Subgroup.mem_sup_left hv0
  · refine sup_le ?_ ?_
    · intro v hv
      rcases degFun_spec v with ⟨c, hc⟩
      have hvi := inv_val_eq hc
      have hle1 : degFun v ≤ 0 := by
        have := chart0_mem_iff.mp hv.1 (degFun v, 0)
        rw [hc, AddMonoidAlgebra.coeff_single] at this
        exact this (Finsupp.mem_support_iff.mpr (by simp [c.ne_zero]))
      have hle2 : -degFun v ≤ 0 := by
        have := chart0_mem_iff.mp hv.2 (-degFun v, 0)
        rw [hvi, AddMonoidAlgebra.coeff_single] at this
        exact this (Finsupp.mem_support_iff.mpr (by simp))
      have hd : degFun v = 0 := by omega
      change Multiplicative.ofAdd (degFun v) = 1
      simp [hd]
    · intro v hv
      rcases degFun_spec v with ⟨c, hc⟩
      have hvi := inv_val_eq hc
      have hge1 : (0 : ℤ) ≤ degFun v := by
        have := chart1_mem_iff.mp hv.1 (degFun v, 0)
        rw [hc, AddMonoidAlgebra.coeff_single] at this
        exact this (Finsupp.mem_support_iff.mpr (by simp [c.ne_zero]))
      have hge2 : (0 : ℤ) ≤ -degFun v := by
        have := chart1_mem_iff.mp hv.2 (-degFun v, 0)
        rw [hvi, AddMonoidAlgebra.coeff_single] at this
        exact this (Finsupp.mem_support_iff.mpr (by simp))
      have hd : degFun v = 0 := by omega
      change Multiplicative.ofAdd (degFun v) = 1
      simp [hd]

private lemma cechPic_equiv_int (k : Type*) [Field k] :
    Nonempty (CechPic k ≃* Multiplicative ℤ) := by
  let e1 := QuotientGroup.quotientKerEquivOfSurjective (degHom k) (degHom_surjective k)
  refine ⟨(QuotientGroup.quotientMulEquivOfEq (degHom_ker_eq k).symm).trans e1⟩

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_228327.main := by
  intro k _
  exact ⟨h0_eq_bot k, cechH1_nontrivial k, cechH1_not_finite k, cechPic_equiv_int k⟩

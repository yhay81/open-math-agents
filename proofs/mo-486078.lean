import OMAStatements.S_mo_486078
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Rat

namespace OMA.P_mo_486078

open OMA.S_mo_486078

private abbrev π : ℝ → AddCircle (1 : ℝ) := QuotientAddGroup.mk

private lemma dense_image_of_surj {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {s : Set X} (hs : Dense s) (hf : Continuous f) (hsurj : Function.Surjective f) :
    Dense (f '' s) := by
  intro y
  rcases hsurj y with ⟨x, rfl⟩
  exact image_closure_subset_closure_image hf ⟨x, hs x, rfl⟩

private lemma mk_eq_zero_iff (x : ℝ) : π x = 0 ↔ ∃ k : ℤ, (k : ℝ) = x := by
  change (x : AddCircle (1 : ℝ)) = 0 ↔ ∃ k : ℤ, (k : ℝ) = x
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa using hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa using hk⟩

private lemma mk_rat_torsion (q : ℚ) : ∃ n : ℕ, 0 < n ∧ n • π (q : ℝ) = 0 := by
  refine ⟨q.den, q.pos, ?_⟩
  change (q.den : ℕ) • (QuotientAddGroup.mk (q : ℝ) : AddCircle (1 : ℝ)) = 0
  rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mk_eq_zero_iff]
  refine ⟨q.num, ?_⟩
  have hq : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
    have h1 : (q.den : ℚ) * q = (q.num : ℚ) := by rw [mul_comm]; exact Rat.mul_den_eq_num q
    exact_mod_cast h1
  exact hq.symm

private lemma mk_irrational_not_torsion {x : ℝ} (hx : Irrational x) :
    ¬ ∃ n : ℕ, 0 < n ∧ n • π x = 0 := by
  rintro ⟨n, hn, h0⟩
  change (n : ℕ) • (QuotientAddGroup.mk x : AddCircle (1 : ℝ)) = 0 at h0
  rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mk_eq_zero_iff] at h0
  rcases h0 with ⟨k, hk⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hn)
  have hx_eq : x = ((k / n : ℚ) : ℝ) := by
    push_cast
    rw [eq_div_iff hn0, mul_comm]
    exact hk.symm
  exact hx ⟨k / n, hx_eq.symm⟩

private lemma mk_inj_on_Ioo {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) (h : π x = π y) : x = y := by
  have hsub : π (x - y) = 0 := by
    change QuotientAddGroup.mk (x - y) = (0 : AddCircle (1 : ℝ))
    rw [QuotientAddGroup.mk_sub, sub_eq_zero]
    exact h
  rw [mk_eq_zero_iff] at hsub
  rcases hsub with ⟨k, hk⟩
  have hk_lt : (k : ℝ) < 1 := by linarith
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith
  have hk_lt_z : k < 1 := by exact_mod_cast hk_lt
  have hk_gt_z : -1 < k := by exact_mod_cast hk_gt
  have hk0 : k = 0 := by omega
  subst hk0
  simp at hk
  linarith

private lemma dense_torsion : Dense torsionLocus := by
  have hprod : Dense (Set.range (fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ)))) := by
    have hq : Dense (Set.range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
    have h2 : Dense (Set.range ((↑) : ℚ → ℝ) ×ˢ Set.range ((↑) : ℚ → ℝ)) := hq.prod hq
    convert h2 using 1
    ext ⟨x, y⟩
    simp
  have hmap : Continuous (fun p : ℝ × ℝ => (π p.1, π p.2)) :=
    (continuous_quotient_mk'.comp continuous_fst).prodMk (continuous_quotient_mk'.comp continuous_snd)
  have hsurj : Function.Surjective (fun p : ℝ × ℝ => (π p.1, π p.2)) := by
    rintro ⟨a, b⟩
    rcases QuotientAddGroup.mk_surjective a with ⟨x, rfl⟩
    rcases QuotientAddGroup.mk_surjective b with ⟨y, rfl⟩
    exact ⟨(x, y), rfl⟩
  have himg := dense_image_of_surj hprod hmap hsurj
  refine himg.mono ?_
  rintro _ ⟨_, ⟨⟨q1, q2⟩, rfl⟩, rfl⟩
  rcases mk_rat_torsion q1 with ⟨n1, hn1, h1⟩
  rcases mk_rat_torsion q2 with ⟨n2, hn2, h2⟩
  refine ⟨n1 * n2, Nat.mul_pos hn1 hn2, ?_⟩
  ext
  · change (n1 * n2) • π (q1 : ℝ) = 0
    rw [mul_comm, mul_nsmul', h1, smul_zero]
  · change (n1 * n2) • π (q2 : ℝ) = 0
    rw [mul_nsmul', h2, smul_zero]

private lemma dense_compl_torsion : Dense torsionLocusᶜ := by
  have hq : Dense (Set.range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
  have hirr : Dense (Set.range (fun q : ℚ => (q : ℝ) + Real.sqrt 2)) := by
    have hcont : Continuous (fun x : ℝ => x + Real.sqrt 2) := continuous_id.add continuous_const
    have hsurj : Function.Surjective (fun x : ℝ => x + Real.sqrt 2) := fun y => ⟨y - Real.sqrt 2, by ring⟩
    have h := dense_image_of_surj hq hcont hsurj
    convert h using 1
    ext x
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨(q : ℝ), ⟨q, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨q, rfl⟩
  have hprod : Dense (Set.range (fun q : ℚ => (q : ℝ) + Real.sqrt 2) ×ˢ (Set.univ : Set ℝ)) :=
    hirr.prod dense_univ
  have hmap : Continuous (fun p : ℝ × ℝ => (π p.1, π p.2)) :=
    (continuous_quotient_mk'.comp continuous_fst).prodMk (continuous_quotient_mk'.comp continuous_snd)
  have hsurj : Function.Surjective (fun p : ℝ × ℝ => (π p.1, π p.2)) := by
    rintro ⟨a, b⟩
    rcases QuotientAddGroup.mk_surjective a with ⟨x, rfl⟩
    rcases QuotientAddGroup.mk_surjective b with ⟨y, rfl⟩
    exact ⟨(x, y), rfl⟩
  have himg := dense_image_of_surj hprod hmap hsurj
  refine himg.mono ?_
  rintro _ ⟨⟨x, y⟩, ⟨⟨q, rfl⟩, _⟩, rfl⟩ hmem
  rcases hmem with ⟨n, hn, h0⟩
  have hfst : n • π ((q : ℝ) + Real.sqrt 2) = 0 := congrArg Prod.fst h0
  have hirr : Irrational ((q : ℝ) + Real.sqrt 2) := fun ⟨r, hr⟩ =>
    irrational_sqrt_two ⟨r - q, by push_cast; linarith⟩
  exact mk_irrational_not_torsion hirr ⟨n, hn, hfst⟩

private lemma not_mem_sqrt_two : (π (Real.sqrt 2), (0 : AddCircle (1 : ℝ))) ∉ torsionLocus := by
  rintro ⟨n, hn, h0⟩
  exact mk_irrational_not_torsion irrational_sqrt_two ⟨n, hn, congrArg Prod.fst h0⟩

private lemma zero_mem_torsion : ((0 : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))) ∈ torsionLocus :=
  ⟨1, Nat.one_pos, by simp⟩

private lemma infinite_torsion : torsionLocus.Infinite := by
  let f : ℕ → AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
    fun n => (π ((1 : ℝ) / (n + 2)), 0)
  have hmem : ∀ n, f n ∈ torsionLocus := fun n => by
    refine ⟨n + 2, by omega, ?_⟩
    ext
    · change (n + 2) • π ((1 : ℝ) / (n + 2)) = 0
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mk_eq_zero_iff]
      refine ⟨1, ?_⟩
      have hne : ((n : ℝ) + 2) ≠ 0 := by positivity
      push_cast
      field_simp [hne]
    · simp [f]
  have hinj : Function.Injective f := by
    intro m n hmn
    have h1 : π ((1 : ℝ) / (m + 2)) = π ((1 : ℝ) / (n + 2)) := congrArg Prod.fst hmn
    have hm0 : (0 : ℝ) < 1 / (m + 2) := by positivity
    have hm1 : (1 : ℝ) / (m + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have hn0 : (0 : ℝ) < 1 / (n + 2) := by positivity
    have hn1 : (1 : ℝ) / (n + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have heq := mk_inj_on_Ioo hm0 hm1 hn0 hn1 h1
    have hinv : (m : ℝ) + 2 = (n : ℝ) + 2 := by
      have := congrArg Inv.inv heq
      simpa using this
    exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))
  exact Set.infinite_of_injective_forall_mem hinj hmem

private lemma infinite_compl_torsion : torsionLocusᶜ.Infinite := by
  let f : ℕ → AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
    fun n => (π (Real.sqrt 2 / (n + 2)), 0)
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hmem : ∀ n, f n ∈ torsionLocusᶜ := fun n h => by
    rcases h with ⟨k, hk, h0⟩
    have hirr : Irrational (Real.sqrt 2 / ((n + 2 : ℕ) : ℝ)) :=
      irrational_sqrt_two.div_natCast (by omega)
    have hirr' : Irrational (Real.sqrt 2 / ((n : ℝ) + 2)) := by
      simpa [Nat.cast_add, Nat.cast_ofNat] using hirr
    exact mk_irrational_not_torsion hirr' ⟨k, hk, congrArg Prod.fst h0⟩
  have hinj : Function.Injective f := by
    intro m n hmn
    have h1 : π (Real.sqrt 2 / (m + 2)) = π (Real.sqrt 2 / (n + 2)) := congrArg Prod.fst hmn
    have hm0 : (0 : ℝ) < Real.sqrt 2 / (m + 2) := by positivity
    have hm1 : Real.sqrt 2 / (m + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have hn0 : (0 : ℝ) < Real.sqrt 2 / (n + 2) := by positivity
    have hn1 : Real.sqrt 2 / (n + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have heq := mk_inj_on_Ioo hm0 hm1 hn0 hn1 h1
    have hmne : (m : ℝ) + 2 ≠ 0 := by positivity
    have hnne : (n : ℝ) + 2 ≠ 0 := by positivity
    have hmul : Real.sqrt 2 * ((n : ℝ) + 2) = Real.sqrt 2 * ((m : ℝ) + 2) := by
      rw [div_eq_div_iff hmne hnne] at heq
      linarith
    have hcast : (m : ℝ) = (n : ℝ) := by
      have := mul_left_cancel₀ (ne_of_gt hsqrt_pos) hmul
      linarith
    exact_mod_cast hcast
  exact Set.infinite_of_injective_forall_mem hinj hmem

end OMA.P_mo_486078

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486078.main) := by
  rintro (hopen | hclosed | hfin | hcfin)
  · have hcl : IsClosed OMA.S_mo_486078.torsionLocusᶜ := hopen.isClosed_compl
    have heq : OMA.S_mo_486078.torsionLocusᶜ = Set.univ := by
      rw [← hcl.closure_eq, OMA.P_mo_486078.dense_compl_torsion.closure_eq]
    have hmem : ((0 : AddCircle (1 : ℝ)), (0 : AddCircle (1 : ℝ))) ∈ OMA.S_mo_486078.torsionLocusᶜ := by
      rw [heq]; trivial
    exact hmem OMA.P_mo_486078.zero_mem_torsion
  · have heq : OMA.S_mo_486078.torsionLocus = Set.univ := by
      rw [← hclosed.closure_eq, OMA.P_mo_486078.dense_torsion.closure_eq]
    have hmem : (QuotientAddGroup.mk (Real.sqrt 2), (0 : AddCircle (1 : ℝ))) ∈ OMA.S_mo_486078.torsionLocus := by
      rw [heq]; trivial
    exact OMA.P_mo_486078.not_mem_sqrt_two hmem
  · exact OMA.P_mo_486078.infinite_torsion hfin
  · exact OMA.P_mo_486078.infinite_compl_torsion hcfin

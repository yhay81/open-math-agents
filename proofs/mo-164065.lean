import OMAStatements.S_mo_164065
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Noetherian.Basic

namespace OMA_Helpers_mo_164065

private lemma span_pow_eq_top {A : Type} [CommRing A] {s : Finset A}
    (hs : Ideal.span (s : Set A) = ⊤) (N : ℕ) :
    Ideal.span ((fun f => f ^ N) '' (s : Set A)) = ⊤ := by
  have hsub : Ideal.span (s : Set A) ≤ (Ideal.span ((fun f => f ^ N) '' (s : Set A))).radical := by
    rw [Ideal.span_le]
    intro f hf
    exact ⟨N, Ideal.subset_span ⟨f, hf, rfl⟩⟩
  rw [hs, top_le_iff] at hsub
  have h1 : (1 : A) ∈ (Ideal.span ((fun f => f ^ N) '' (s : Set A))).radical := by
    rw [hsub]; trivial
  rcases h1 with ⟨k, hk⟩
  rw [one_pow] at hk
  exact Ideal.eq_top_of_isUnit_mem _ hk isUnit_one

private lemma exists_pow_mul_mem {A : Type} [CommRing A] (f : A) {I : Ideal A} {a : A}
    (ha : algebraMap A (Localization.Away f) a ∈ I.map (algebraMap A (Localization.Away f))) :
    ∃ k : ℕ, f ^ k * a ∈ I := by
  have hmem := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f)
    (Localization.Away f)).1 ha
  rcases hmem with ⟨⟨⟨x, hxI⟩, ⟨c, k, rfl⟩⟩, hmul⟩
  have hmul' : algebraMap A (Localization.Away f) (f ^ k * a) =
      algebraMap A (Localization.Away f) x := by
    rw [map_mul, mul_comm]
    exact hmul
  rcases (IsLocalization.eq_iff_exists (Submonoid.powers f) (Localization.Away f)).1 hmul' with
    ⟨⟨d, m, rfl⟩, hd⟩
  refine ⟨m + k, ?_⟩
  have heq : f ^ (m + k) * a = f ^ m * x := by
    rw [pow_add, mul_assoc]
    exact hd
  rw [heq]
  exact I.mul_mem_left _ hxI

private lemma mem_of_map_mem {A : Type} [CommRing A] {s : Finset A}
    (hs : Ideal.span (s : Set A) = ⊤) {I : Ideal A} {a : A}
    (ha : ∀ f ∈ s, algebraMap A (Localization.Away f) a ∈
      I.map (algebraMap A (Localization.Away f))) : a ∈ I := by
  have hpow : ∀ f ∈ s, ∃ k : ℕ, f ^ k * a ∈ I := fun f hf => exists_pow_mul_mem f (ha f hf)
  classical
  let n : A → ℕ := fun f => if h : f ∈ s then (hpow f h).choose else 0
  let N : ℕ := s.sup n
  have hN : ∀ f ∈ s, f ^ N * a ∈ I := by
    intro f hf
    have hle : n f ≤ N := Finset.le_sup hf
    have hfn : f ^ (n f) * a ∈ I := by
      simpa [n, hf] using (hpow f hf).choose_spec
    have hmul : f ^ N * a = f ^ (N - n f) * (f ^ (n f) * a) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [hmul]
    exact I.mul_mem_left _ hfn
  have h1 : (1 : A) ∈ Ideal.span ((fun f => f ^ N) '' (s : Set A)) := by
    rw [span_pow_eq_top hs N]; trivial
  have h1a : (1 : A) * a ∈ I := by
    refine Submodule.span_induction (p := fun x _ => x * a ∈ I) ?_ ?_ ?_ ?_ h1
    · rintro _ ⟨f, hf, rfl⟩
      exact hN f hf
    · simp
    · intro x y _ _ hx hy
      rw [add_mul]
      exact I.add_mem hx hy
    · intro c x _ hx
      rw [smul_eq_mul, mul_assoc]
      exact I.mul_mem_left c hx
  simpa using h1a

private lemma exists_num_mem {A : Type} [CommRing A] (f : A) {I : Ideal A}
    {y : Localization.Away f} (hy : y ∈ I.map (algebraMap A (Localization.Away f))) :
    ∃ (x : A) (k : ℕ), x ∈ I ∧
      algebraMap A (Localization.Away f) (f ^ k) * y = algebraMap A (Localization.Away f) x := by
  obtain ⟨x, c, hyx⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers f) y
  have h1 : algebraMap A (Localization.Away f) c * y =
      algebraMap A (Localization.Away f) x := by
    rw [← hyx]
    exact IsLocalization.mk'_spec' (Localization.Away f) x c
  rcases c with ⟨_, k, rfl⟩
  have hmem : algebraMap A (Localization.Away f) x ∈ I.map (algebraMap A (Localization.Away f)) := by
    rw [← h1]
    exact Ideal.mul_mem_left _ _ hy
  rcases exists_pow_mul_mem f hmem with ⟨m, hm⟩
  refine ⟨f ^ m * x, m + k, hm, ?_⟩
  calc algebraMap A (Localization.Away f) (f ^ (m + k)) * y
      = algebraMap A (Localization.Away f) (f ^ m) *
          (algebraMap A (Localization.Away f) (f ^ k) * y) := by
        rw [pow_add, map_mul, mul_assoc]
    _ = algebraMap A (Localization.Away f) (f ^ m) * algebraMap A (Localization.Away f) x := by
        rw [h1]
    _ = algebraMap A (Localization.Away f) (f ^ m * x) := (map_mul _ _ _).symm

end OMA_Helpers_mo_164065

theorem OMA.solution : type_of% @OMA.S_mo_164065.main := by
  classical
  intro A _ s hs hnoeth
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  have hfg : ∀ f ∈ s, ∃ G : Finset A, (G : Set A) ⊆ I ∧
      I.map (algebraMap A (Localization.Away f)) ≤
        (Ideal.span (G : Set A)).map (algebraMap A (Localization.Away f)) := by
    intro f hf
    have := hnoeth f hf
    obtain ⟨S, hS⟩ := (isNoetherianRing_iff_ideal_fg (Localization.Away f)).1 this
      (I.map (algebraMap A (Localization.Away f)))
    have hmemS : ∀ y ∈ S, y ∈ I.map (algebraMap A (Localization.Away f)) := by
      intro y hy
      rw [← hS]
      exact Ideal.subset_span hy
    let pick : Localization.Away f → A := fun y =>
      if hy : y ∈ S then
        (OMA_Helpers_mo_164065.exists_num_mem f (hmemS y hy)).choose
      else 0
    refine ⟨S.image pick, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.1 hx with ⟨y, hyS, rfl⟩
      simpa [pick, hyS] using
        (OMA_Helpers_mo_164065.exists_num_mem f (hmemS y hyS)).choose_spec.choose_spec.1
    · rw [← hS, Ideal.span_le]
      intro y hyS
      have hspec := (OMA_Helpers_mo_164065.exists_num_mem f (hmemS y hyS)).choose_spec.choose_spec
      set k := (OMA_Helpers_mo_164065.exists_num_mem f (hmemS y hyS)).choose_spec.choose
      have hpick_eq : pick y = (OMA_Helpers_mo_164065.exists_num_mem f (hmemS y hyS)).choose :=
        dif_pos hyS
      have heq : algebraMap A (Localization.Away f) (f ^ k) * y =
          algebraMap A (Localization.Away f) (pick y) := by
        rw [hpick_eq]
        exact hspec.2
      have hpick : algebraMap A (Localization.Away f) (pick y) ∈
          (Ideal.span (S.image pick : Set A)).map (algebraMap A (Localization.Away f)) :=
        Ideal.mem_map_of_mem _ (Ideal.subset_span (Finset.mem_image_of_mem pick hyS))
      have hunit : IsUnit (algebraMap A (Localization.Away f) (f ^ k)) :=
        IsLocalization.map_units (Localization.Away f) (⟨f ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers f)
      rcases hunit with ⟨u, hu⟩
      have hy_eq : y = (u⁻¹ : (Localization.Away f)ˣ) *
          algebraMap A (Localization.Away f) (pick y) := by
        rw [← heq, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
      rw [hy_eq]
      exact Ideal.mul_mem_left _ _ hpick
  let G : A → Finset A := fun f => if hf : f ∈ s then (hfg f hf).choose else ∅
  let T : Finset A := s.biUnion G
  have hTI : (T : Set A) ⊆ I := by
    intro x hx
    rcases Finset.mem_biUnion.1 (Finset.mem_coe.1 hx) with ⟨f, hfs, hxG⟩
    have hsub : (G f : Set A) ⊆ I := by
      simpa [G, hfs] using (hfg f hfs).choose_spec.1
    exact hsub hxG
  refine ⟨T, le_antisymm (Ideal.span_le.2 hTI) ?_⟩
  intro a haI
  refine OMA_Helpers_mo_164065.mem_of_map_mem hs fun f hfs => ?_
  have h1 : algebraMap A (Localization.Away f) a ∈
      I.map (algebraMap A (Localization.Away f)) := Ideal.mem_map_of_mem _ haI
  have h2 : I.map (algebraMap A (Localization.Away f)) ≤
      (Ideal.span (G f : Set A)).map (algebraMap A (Localization.Away f)) := by
    simpa [G, hfs] using (hfg f hfs).choose_spec.2
  have h3 : Ideal.span (G f : Set A) ≤ Ideal.span (T : Set A) :=
    Ideal.span_mono fun x hx => Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨f, hfs, hx⟩)
  exact Ideal.map_mono h3 (h2 h1)

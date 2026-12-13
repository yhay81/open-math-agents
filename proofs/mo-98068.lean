import OMAStatements.S_mo_98068
import Mathlib.RingTheory.Ideal.Span
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

open OMA.S_mo_98068

namespace OMA_Helpers

private lemma eq_zero_of_sq_eq_zero_of_semisimple {R : Type} [CommRing R]
    (hss : IsSemisimpleRing R) {x : R} (hx : x ^ 2 = 0) : x = 0 := by
  obtain ⟨J, hinf, hsup⟩ := hss (Ideal.span {x})
  have h1 : (1 : R) ∈ Ideal.span {x} ⊔ J := by rw [hsup]; trivial
  rw [Submodule.mem_sup] at h1
  rcases h1 with ⟨e, he, f, hf, hef⟩
  have he_mul : e * f ∈ Ideal.span {x} ⊓ J :=
    ⟨Ideal.mul_mem_right f _ he, Ideal.mul_mem_left _ e hf⟩
  rw [hinf, Submodule.mem_bot] at he_mul
  have he_idem : e * e = e := by
    calc
      e * e = e * e + e * f := by rw [he_mul, add_zero]
      _ = e * (e + f) := by ring
      _ = e * 1 := by rw [hef]
      _ = e := mul_one e
  rw [Ideal.mem_span_singleton] at he
  rcases he with ⟨r, rfl⟩
  have he0 : x * r = 0 := by
    calc
      x * r = (x * r) * (x * r) := he_idem.symm
      _ = x ^ 2 * r ^ 2 := by ring
      _ = 0 * r ^ 2 := by rw [hx]
      _ = 0 := zero_mul _
  have hf1 : f = 1 := by
    rw [he0, zero_add] at hef
    exact hef
  have hxJ : x ∈ J := by
    rw [← mul_one x, ← hf1]
    exact Ideal.mul_mem_left J x hf
  have hxinf : x ∈ Ideal.span {x} ⊓ J := ⟨Ideal.subset_span rfl, hxJ⟩
  rw [hinf, Submodule.mem_bot] at hxinf
  exact hxinf

private lemma isReduced_of_semisimple {R : Type} [CommRing R]
    (hss : IsSemisimpleRing R) : IsReduced R := by
  refine ⟨fun x hx => ?_⟩
  rcases hx with ⟨n, hn⟩
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    match n with
    | 0 =>
      simp only [pow_zero] at hn
      calc
        x = x * 1 := (mul_one x).symm
        _ = x * 0 := by rw [hn]
        _ = 0 := mul_zero x
    | 1 => simpa using hn
    | m + 2 =>
      have hsq : (x ^ (m + 1)) ^ 2 = 0 := by
        calc
          (x ^ (m + 1)) ^ 2 = x ^ (m + 2) * x ^ m := by ring
          _ = 0 * x ^ m := by rw [hn]
          _ = 0 := zero_mul _
      have hm1 : x ^ (m + 1) = 0 := eq_zero_of_sq_eq_zero_of_semisimple hss hsq
      exact ih (m + 1) (by omega) x hm1

private lemma exists_nonzero_idempotent_of_reduced_fin {k R : Type}
    [Field k] [CommRing R] [Algebra k R] [Module.Finite k R] [IsReduced R]
    {I : Ideal R} (hI : I ≠ ⊥) :
    ∃ e ∈ I, e ≠ 0 ∧ e * e = e := by
  classical
  have hex : ∃ d : ℕ, ∃ M : Ideal R, M ≤ I ∧ M ≠ ⊥ ∧ Module.finrank k (M.restrictScalars k) = d :=
    ⟨Module.finrank k (I.restrictScalars k), I, le_refl I, hI, rfl⟩
  let d₀ := Nat.find hex
  obtain ⟨M, hMI, hMne, hMdim⟩ := Nat.find_spec hex
  have hMmin : ∀ N : Ideal R, N ≤ I → N ≠ ⊥ → d₀ ≤ Module.finrank k (N.restrictScalars k) := by
    intro N hNI hNne
    exact Nat.find_min' hex ⟨N, hNI, hNne, rfl⟩
  have hM_exists_ne : ∃ m ∈ M, m ≠ 0 := by
    by_contra h
    push_neg at h
    apply hMne
    ext x
    simp only [Submodule.mem_bot]
    exact ⟨fun hx => h x hx, fun hx => hx ▸ M.zero_mem⟩
  obtain ⟨m, hmM, hm0⟩ := hM_exists_ne
  let mM : Ideal R :=
    { carrier := {y | ∃ z ∈ M, y = m * z}
      add_mem' := by
        rintro _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
        exact ⟨z₁ + z₂, M.add_mem hz₁ hz₂, by ring⟩
      zero_mem' := ⟨0, M.zero_mem, by ring⟩
      smul_mem' := by
        rintro r _ ⟨z, hz, rfl⟩
        exact ⟨r * z, Ideal.mul_mem_left M r hz, by simp [smul_eq_mul]; ring⟩ }
  have hmM_le : mM ≤ M := by
    rintro _ ⟨z, hz, rfl⟩
    exact Ideal.mul_mem_left M m hz
  have hmM_ne : mM ≠ ⊥ := by
    intro hbot
    have hmem : m * m ∈ mM := ⟨m, hmM, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have hsq : m ^ 2 = 0 := by simpa [sq] using hmem
    exact hm0 (IsReduced.eq_zero m ⟨2, hsq⟩)
  have hmM_eq : mM = M := by
    by_contra hne
    have hlt : mM.restrictScalars k < M.restrictScalars k :=
      lt_of_le_of_ne hmM_le (fun h => hne (by ext x; exact SetLike.ext_iff.mp h x))
    have hdim_lt : Module.finrank k (mM.restrictScalars k) <
        Module.finrank k (M.restrictScalars k) :=
      Submodule.finrank_lt_finrank_of_lt hlt
    have hdim_ge : d₀ ≤ Module.finrank k (mM.restrictScalars k) :=
      hMmin mM (le_trans hmM_le hMI) hmM_ne
    omega
  have hm_in_mM : m ∈ mM := by rw [hmM_eq]; exact hmM
  rcases hm_in_mM with ⟨e, heM, hme⟩
  let A : Ideal R :=
    { carrier := {x | x ∈ M ∧ x * m = 0}
      add_mem' := by
        rintro x y ⟨hxM, hxm⟩ ⟨hyM, hym⟩
        exact ⟨M.add_mem hxM hyM, by rw [add_mul, hxm, hym, add_zero]⟩
      zero_mem' := ⟨M.zero_mem, zero_mul m⟩
      smul_mem' := by
        rintro r x ⟨hxM, hxm⟩
        exact ⟨Ideal.mul_mem_left M r hxM, by simp [smul_eq_mul, mul_assoc, hxm]⟩ }
  have hA_le : A ≤ M := fun _ hx => hx.1
  have hA_lt : A ≠ M := by
    intro hEq
    have hmA : m ∈ A := by rw [hEq]; exact hmM
    have hsq : m ^ 2 = 0 := by simpa [sq] using hmA.2
    exact hm0 (IsReduced.eq_zero m ⟨2, hsq⟩)
  have hA_bot : A = ⊥ := by
    by_contra hAne
    have hlt : A.restrictScalars k < M.restrictScalars k :=
      lt_of_le_of_ne hA_le (fun h => hA_lt (by ext x; exact SetLike.ext_iff.mp h x))
    have hdim_lt : Module.finrank k (A.restrictScalars k) <
        Module.finrank k (M.restrictScalars k) :=
      Submodule.finrank_lt_finrank_of_lt hlt
    have hdim_ge : d₀ ≤ Module.finrank k (A.restrictScalars k) :=
      hMmin A (le_trans hA_le hMI) hAne
    omega
  have he_idem : e * e = e := by
    have hmemA : e * e - e ∈ A := by
      refine ⟨M.sub_mem (Ideal.mul_mem_left M e heM) heM, ?_⟩
      calc
        (e * e - e) * m = e * (m * e) - m * e := by ring
        _ = e * m - m := by rw [← hme]
        _ = m * e - m := by ring
        _ = m - m := by rw [← hme]
        _ = 0 := sub_self m
    rw [hA_bot, Submodule.mem_bot] at hmemA
    exact sub_eq_zero.mp hmemA
  have he0 : e ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hme
    exact hm0 hme
  exact ⟨e, hMI heM, he0, he_idem⟩

private lemma semisimple_of_reduced_fin {k R : Type}
    [Field k] [CommRing R] [Algebra k R] [Module.Finite k R] [IsReduced R] :
    IsSemisimpleRing R := by
  have hind : ∀ d : ℕ, ∀ I : Ideal R, Module.finrank k (I.restrictScalars k) = d →
      ∃ J : Ideal R, I ⊓ J = ⊥ ∧ I ⊔ J = ⊤ := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro I hIdim
      by_cases hI : I = ⊥
      · exact ⟨⊤, by simp [hI], by simp [hI]⟩
      · obtain ⟨e, heI, he0, he_idem⟩ := exists_nonzero_idempotent_of_reduced_fin (k := k) hI
        let I' : Ideal R := I ⊓ Ideal.span {1 - e}
        have hI'_lt : I'.restrictScalars k < I.restrictScalars k := by
          refine lt_of_le_of_ne (fun _ hx => hx.1) fun hEq => ?_
          have heI' : e ∈ I' := by
            have : e ∈ I.restrictScalars k := heI
            rw [← hEq] at this
            exact this
          have hspan : e ∈ Ideal.span {1 - e} := heI'.2
          rw [Ideal.mem_span_singleton] at hspan
          rcases hspan with ⟨r, hr⟩
          have hezero : e = 0 := by
            calc
              e = e * e := he_idem.symm
              _ = ((1 - e) * r) * e := by nth_rw 1 [hr]
              _ = (e - e * e) * r := by ring
              _ = (e - e) * r := by rw [he_idem]
              _ = 0 := by ring
          exact he0 hezero
        have hdim_lt : Module.finrank k (I'.restrictScalars k) < d := by
          rw [← hIdim]
          exact Submodule.finrank_lt_finrank_of_lt hI'_lt
        obtain ⟨J', hinf', hsup'⟩ := ih (Module.finrank k (I'.restrictScalars k)) hdim_lt I' rfl
        let J : Ideal R := J' ⊓ Ideal.span {1 - e}
        refine ⟨J, ?_, ?_⟩
        · ext x
          simp only [Submodule.mem_inf, Submodule.mem_bot, J]
          constructor
          · rintro ⟨hxI, hxJ', hx1e⟩
            have hxinf' : x ∈ I' ⊓ J' := ⟨⟨hxI, hx1e⟩, hxJ'⟩
            rw [hinf', Submodule.mem_bot] at hxinf'
            exact hxinf'
          · rintro rfl
            exact ⟨I.zero_mem, J'.zero_mem, (Ideal.span {1 - e}).zero_mem⟩
        · rw [Ideal.eq_top_iff_one]
          have h1' : (1 : R) ∈ I' ⊔ J' := by rw [hsup']; trivial
          rw [Submodule.mem_sup] at h1'
          rcases h1' with ⟨a, haI', b, hbJ', hab⟩
          have haI : e + a * (1 - e) ∈ I :=
            I.add_mem heI (Ideal.mul_mem_right (1 - e) I haI'.1)
          have hbJ : b * (1 - e) ∈ J :=
            ⟨Ideal.mul_mem_right (1 - e) J' hbJ',
              Ideal.mul_mem_left _ b (Ideal.subset_span rfl)⟩
          have hsum : (e + a * (1 - e)) + b * (1 - e) = 1 := by
            calc
              (e + a * (1 - e)) + b * (1 - e) = e + (a + b) * (1 - e) := by ring
              _ = e + 1 * (1 - e) := by rw [hab]
              _ = 1 := by ring
          rw [← hsum]
          exact Submodule.add_mem_sup haI hbJ
  intro I
  exact hind (Module.finrank k (I.restrictScalars k)) I rfl

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_98068.main := by
  refine ⟨fun R _ hss => OMA_Helpers.isReduced_of_semisimple hss, ?_⟩
  intro k R _ _ _ _
  exact ⟨OMA_Helpers.isReduced_of_semisimple, fun hred =>
    @OMA_Helpers.semisimple_of_reduced_fin k R _ _ _ _ hred⟩

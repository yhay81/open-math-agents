import OMAStatements.S_mo_448833
import Mathlib

open OMA.S_mo_448833

theorem OMA.solution : type_of% @OMA.S_mo_448833.main := by
  have hmap_nil : ∀ (R : Type _) (S : Type _) [CommRing R] [CommRing S]
      (f : R →+* S), ∀ x ∈ nilradical R, f x ∈ nilradical S := by
    intro R S _ _ f x ⟨n, hn⟩
    exact ⟨n, by
      change (f x) ^ n = 0
      rw [← map_pow, show x ^ n = 0 from hn, map_zero]⟩
  refine ⟨?_, ?_, ?_, hmap_nil⟩
  · intro R _
    have hred : IsReduced (R ⧸ nilradical R) := by
      refine ⟨fun q ⟨n, hn⟩ => ?_⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
      obtain ⟨m, hm⟩ := hn
      rw [← pow_mul] at hm
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ⟨n * m, hm⟩
    refine ⟨hred, fun T _ _ φ => ?_⟩
    have hle : nilradical R ≤ RingHom.ker φ := by
      intro r ⟨n, hn⟩
      change φ r = 0
      apply IsNilpotent.eq_zero
      exact ⟨n, by rw [← map_pow, hn, map_zero]⟩
    refine ⟨Ideal.Quotient.lift (nilradical R) φ (fun r hr => hle hr), ?_, ?_⟩
    · ext r; rfl
    · intro ψ hψ
      apply Ideal.Quotient.ringHom_ext
      exact hψ
  · intro R _ _
    have hbot : nilradical R = ⊥ := by
      ext r
      simp only [Submodule.mem_bot]
      constructor
      · intro hr; exact IsNilpotent.eq_zero hr
      · rintro rfl; exact IsNilpotent.zero
    refine ⟨hbot, ⟨((Ideal.quotEquivOfEq hbot).trans (RingEquiv.quotientBot R)).symm⟩⟩
  · intro R S _ _ f hsurj hker
    have hcomap : (nilradical S).comap f = nilradical R := by
      ext r
      constructor
      · rintro ⟨n, hn⟩
        rw [← map_pow] at hn
        have hmem : r ^ n ∈ RingHom.ker f := hn
        obtain ⟨m, hm⟩ := hker hmem
        rw [← pow_mul] at hm
        exact ⟨n * m, hm⟩
      · exact hmap_nil R S f r
    let φ : R →+* (S ⧸ nilradical S) := (Ideal.Quotient.mk (nilradical S)).comp f
    have hφsurj : Function.Surjective φ := Ideal.Quotient.mk_surjective.comp hsurj
    have hφker : RingHom.ker φ = nilradical R := by
      ext r
      change Ideal.Quotient.mk (nilradical S) (f r) = 0 ↔ r ∈ nilradical R
      rw [Ideal.Quotient.eq_zero_iff_mem, ← hcomap]
      rfl
    exact ⟨(Ideal.quotEquivOfEq hφker.symm).trans (RingHom.quotientKerEquivOfSurjective hφsurj)⟩

import OMAStatements.S_mo_296284
import Mathlib.Algebra.Module.Projective

namespace OMA_Helpers

open OMA.S_mo_296284

private lemma exists_ker_proj {R M N : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]
    (f : M →ₗ[R] N) :
    ∃ p : M →ₗ[R] LinearMap.ker f, ∀ z : LinearMap.ker f, p z.1 = z := by
  -- LinearMap.range f is a submodule of the f.g. free module N over the PID R,
  -- hence finitely generated and torsion-free, so free and projective!
  have : IsNoetherian R N := isNoetherian_of_isNoetherianRing_of_finite R N
  have : Module.Finite R (LinearMap.range f) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.range f))
  have : Module.IsTorsionFree R (LinearMap.range f) := inferInstance
  have : Module.Free R (LinearMap.range f) := Module.free_of_finite_type_torsion_free'
  have : Module.Projective R (LinearMap.range f) := Module.Projective.of_free
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    (LinearMap.rangeRestrict f) LinearMap.id (fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩)
  have hfs : ∀ y : LinearMap.range f, f (s y) = y.1 := by
    intro y
    have := LinearMap.congr_fun hs y
    exact congrArg Subtype.val this
  let p : M →ₗ[R] LinearMap.ker f :=
    LinearMap.codRestrict (LinearMap.ker f) (LinearMap.id - s.comp (LinearMap.rangeRestrict f))
      (fun x => by
        simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
          LinearMap.comp_apply, map_sub, hfs]
        exact sub_self _)
  refine ⟨p, ?_⟩
  intro z
  apply Subtype.ext
  have hz : LinearMap.rangeRestrict f z.1 = 0 := by
    apply Subtype.ext
    exact z.2
  simp [p, hz]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_296284.main := by
  intro R _ _ _ C _ _ _ _ d hd
  have hproj : ∀ n : ℕ, ∃ p : C n →ₗ[R] LinearMap.ker (d n),
      ∀ z : LinearMap.ker (d n), p z.1 = z := fun n =>
    OMA_Helpers.exists_ker_proj (d n)
  choose p hp using hproj
  let φ : ∀ n : ℕ, C n →ₗ[R] OMA.S_mo_296284.cohom d n := fun n =>
    match n with
    | 0 => p 0
    | n + 1 =>
        (Submodule.mkQ ((LinearMap.range (d n)).comap (LinearMap.ker (d (n + 1))).subtype)).comp
          (p (n + 1))
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro n x
    have hmem : d n x ∈ LinearMap.ker (d (n + 1)) := hd n x
    let z : LinearMap.ker (d (n + 1)) := ⟨d n x, hmem⟩
    change Submodule.Quotient.mk (p (n + 1) z.1) = 0
    rw [hp (n + 1) z]
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨x, rfl⟩
  · intro z
    exact hp 0 z
  · intro n z
    change Submodule.Quotient.mk (p (n + 1) z.1) = Submodule.Quotient.mk z
    rw [hp (n + 1) z]

import OMAStatements.S_mo_355810
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

private noncomputable def quotientPairEquiv (R : Type) [CommRing R] (a b u v : R)
    (huv : u * a + v * b = 1) :
    ((R × R) ⧸ Submodule.span R ({(a, b)} : Set (R × R))) ≃ₗ[R] R := by
  set N : Submodule R (R × R) := Submodule.span R ({(a, b)} : Set (R × R))
  let fwd0 : (R × R) →ₗ[R] R :=
    { toFun := fun p => b * p.1 - a * p.2
      map_add' := fun p₁ p₂ => by simp only [Prod.fst_add, Prod.snd_add]; ring
      map_smul' := fun r p => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring }
  have hker : N ≤ LinearMap.ker fwd0 := by
    rw [Submodule.span_le]
    rintro p hp
    rcases Set.mem_singleton_iff.mp hp with rfl
    change b * a - a * b = 0
    ring
  let fwd : ((R × R) ⧸ N) →ₗ[R] R := Submodule.liftQ N fwd0 hker
  let bwd : R →ₗ[R] ((R × R) ⧸ N) :=
    { toFun := fun t => Submodule.Quotient.mk (v * t, -u * t)
      map_add' := fun t₁ t₂ => by
        rw [← Submodule.Quotient.mk_add]
        congr 1
        ext <;> simp <;> ring
      map_smul' := fun r t => by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        congr 1
        ext <;> simp <;> ring }
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · apply LinearMap.ext
    intro t
    simp only [LinearMap.comp_apply, LinearMap.id_apply, bwd, LinearMap.coe_mk, AddHom.coe_mk,
      fwd, Submodule.liftQ_apply, fwd0]
    calc
      b * (v * t) - a * (-u * t) = (u * a + v * b) * t := by ring
      _ = 1 * t := by rw [huv]
      _ = t := one_mul t
  · apply Submodule.linearMap_qext
    apply LinearMap.ext
    intro p
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply, fwd,
      Submodule.liftQ_apply, fwd0, bwd, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Submodule.Quotient.eq]
    have hdiff : (v * (b * p.1 - a * p.2), -u * (b * p.1 - a * p.2)) - p =
        (-(u * p.1 + v * p.2)) • (a, b) := by
      ext
      · calc
          v * (b * p.1 - a * p.2) - p.1
              = (v * b - 1) * p.1 - v * a * p.2 := by ring
          _ = (-u * a) * p.1 - v * a * p.2 := by
                have : v * b - 1 = -u * a := by
                  calc v * b - 1 = v * b - (u * a + v * b) := by rw [huv]
                    _ = -u * a := by ring
                rw [this]
          _ = -(u * p.1 + v * p.2) * a := by ring
      · calc
          -u * (b * p.1 - a * p.2) - p.2
              = -u * b * p.1 + (u * a - 1) * p.2 := by ring
          _ = -u * b * p.1 + (-v * b) * p.2 := by
                have : u * a - 1 = -v * b := by
                  calc u * a - 1 = u * a - (u * a + v * b) := by rw [huv]
                    _ = -v * b := by ring
                rw [this]
          _ = -(u * p.1 + v * p.2) * b := by ring
    rw [hdiff]
    exact Submodule.smul_mem N _ (Submodule.subset_span (Set.mem_singleton _))

theorem OMA.solution : type_of% @OMA.S_mo_355810.main := by
  intro k _ q f A ι I R π htop
  have h1 : (1 : A) ∈ Ideal.span ({ι f, ι (MvPolynomial.pderiv 0 f), ι (MvPolynomial.pderiv 1 f)} : Set A) := by
    rw [htop]; exact Submodule.mem_top
  rw [Ideal.mem_span_insert] at h1
  rcases h1 with ⟨c₀, z₁, hz₁, h1eq⟩
  rw [Ideal.mem_span_insert] at hz₁
  rcases hz₁ with ⟨u₀, z₂, hz₂, hz₁eq⟩
  rw [Ideal.mem_span_singleton] at hz₂
  rcases hz₂ with ⟨v₀, rfl⟩
  set a : R := π (MvPolynomial.pderiv 0 f)
  set b : R := π (MvPolynomial.pderiv 1 f)
  set u : R := Ideal.Quotient.mk I u₀
  set v : R := Ideal.Quotient.mk I v₀
  have hf0 : Ideal.Quotient.mk I (ι f) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have huv : u * a + v * b = 1 := by
    have hproj := congrArg (Ideal.Quotient.mk I) h1eq
    rw [hz₁eq] at hproj
    simp only [map_one, map_add, map_mul, hf0, mul_zero, zero_add] at hproj
    have hproj' : u * a + b * v = 1 := hproj.symm
    rw [mul_comm b v] at hproj'
    exact hproj'
  exact ⟨quotientPairEquiv R a b u v huv⟩

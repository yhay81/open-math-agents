import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Unitary Representations of GL_2(Q_p)

Source: https://mathoverflow.net/questions/101303

For a prime p and G = GL_2(Q_p), consider:
- S_1: unitarizable smooth irreducible representations of G over C up to linear equivalence,
- S_2: unitary smooth irreducible representations of G over C up to unitary equivalence,
- S_3: Hilbert-irreducible strongly continuous representations of G on complex Hilbert spaces
  up to bounded equivalence.

The question asks whether the natural maps F : S_2 -> S_1 (forgetting the Hermitian form)
and C : S_2 -> S_3 (Hilbert-space completion) are bijections.
-/

open scoped Topology

namespace OMA.S_mo_101303

/-- The p-adic general linear group GL_2(Q_p). -/
abbrev GL2Padic (p : ℕ) [Fact p.Prime] := Matrix.GeneralLinearGroup (Fin 2) ℚ_[p]

/-- A unitary smooth irreducible complex representation of GL_2(Q_p). -/
structure UnitarySmoothIrrep (p : ℕ) [Fact p.Prime] where
  V : Type
  [normedAddCommGroup : NormedAddCommGroup V]
  [innerProductSpace : InnerProductSpace ℂ V]
  [nontrivial : Nontrivial V]
  ρ : GL2Padic p →* (V →ₗ[ℂ] V)
  isSmooth : ∀ v : V, IsOpen {g : GL2Padic p | ρ g v = v}
  isIrred : ∀ W : Submodule ℂ V, (∀ g : GL2Padic p, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤
  isUnitary : ∀ g : GL2Padic p, ∀ v : V, ‖ρ g v‖ = ‖v‖

instance {p : ℕ} [Fact p.Prime] (R : UnitarySmoothIrrep p) : NormedAddCommGroup R.V :=
  R.normedAddCommGroup

instance {p : ℕ} [Fact p.Prime] (R : UnitarySmoothIrrep p) : InnerProductSpace ℂ R.V :=
  R.innerProductSpace

instance {p : ℕ} [Fact p.Prime] (R : UnitarySmoothIrrep p) : Nontrivial R.V :=
  R.nontrivial

/-- A Hilbert-irreducible strongly continuous representation of GL_2(Q_p) on a complex
Hilbert space. -/
structure HilbertIrrep (p : ℕ) [Fact p.Prime] where
  H : Type
  [normedAddCommGroup : NormedAddCommGroup H]
  [innerProductSpace : InnerProductSpace ℂ H]
  [completeSpace : CompleteSpace H]
  [nontrivial : Nontrivial H]
  π : GL2Padic p →* (H →L[ℂ] H)
  isStronglyContinuous : ∀ v : H, Continuous (fun g : GL2Padic p => π g v)
  isHilbertIrred : ∀ W : Submodule ℂ H, IsClosed (W : Set H) →
    (∀ g : GL2Padic p, ∀ v ∈ W, π g v ∈ W) → W = ⊥ ∨ W = ⊤

instance {p : ℕ} [Fact p.Prime] (H : HilbertIrrep p) : NormedAddCommGroup H.H :=
  H.normedAddCommGroup

instance {p : ℕ} [Fact p.Prime] (H : HilbertIrrep p) : InnerProductSpace ℂ H.H :=
  H.innerProductSpace

instance {p : ℕ} [Fact p.Prime] (H : HilbertIrrep p) : CompleteSpace H.H :=
  H.completeSpace

instance {p : ℕ} [Fact p.Prime] (H : HilbertIrrep p) : Nontrivial H.H :=
  H.nontrivial

/-- Equivalence of representations (in S_1). -/
def EquivRep {p : ℕ} [Fact p.Prime] (R₁ R₂ : UnitarySmoothIrrep p) : Prop :=
  ∃ T : R₁.V ≃ₗ[ℂ] R₂.V, ∀ g : GL2Padic p, ∀ v : R₁.V, T (R₁.ρ g v) = R₂.ρ g (T v)

/-- Unitary equivalence of unitary representations (in S_2). -/
def UnitaryEquivRep {p : ℕ} [Fact p.Prime] (R₁ R₂ : UnitarySmoothIrrep p) : Prop :=
  ∃ T : R₁.V ≃ₗᵢ[ℂ] R₂.V, ∀ g : GL2Padic p, ∀ v : R₁.V, T (R₁.ρ g v) = R₂.ρ g (T v)

/-- The continuous linear map on the Hilbert-space completion induced by a unitary operator. -/
noncomputable def completionOp {p : ℕ} [Fact p.Prime] (R : UnitarySmoothIrrep p)
    (g : GL2Padic p) :
    UniformSpace.Completion R.V →L[ℂ] UniformSpace.Completion R.V := by
  let f : R.V →ₗᵢ[ℂ] R.V := ⟨R.ρ g, R.isUnitary g⟩
  have hf : UniformContinuous f := f.isometry.uniformContinuous
  refine
    { toFun := UniformSpace.Completion.map f
      map_add' := fun x y => by
        refine UniformSpace.Completion.induction_on₂ x y ?_ ?_
        · exact isClosed_eq
            ((UniformSpace.Completion.continuous_map (f := f)).comp continuous_add)
            (((UniformSpace.Completion.continuous_map (f := f)).comp continuous_fst).add
              ((UniformSpace.Completion.continuous_map (f := f)).comp continuous_snd))
        · intro a b
          rw [← UniformSpace.Completion.coe_add,
            UniformSpace.Completion.map_coe hf,
            UniformSpace.Completion.map_coe hf,
            UniformSpace.Completion.map_coe hf,
            ← UniformSpace.Completion.coe_add,
            map_add]
      map_smul' := fun c x => by
        refine UniformSpace.Completion.induction_on x ?_ ?_
        · exact isClosed_eq
            (UniformSpace.Completion.continuous_map.comp (continuous_const_smul c))
            ((continuous_const_smul c).comp UniformSpace.Completion.continuous_map)
        · intro a
          rw [← UniformSpace.Completion.coe_smul,
            UniformSpace.Completion.map_coe hf,
            UniformSpace.Completion.map_coe hf,
            ← UniformSpace.Completion.coe_smul,
            map_smul]
          rfl
      cont := UniformSpace.Completion.continuous_map }

/-- Bounded equivalence between the completions of two unitary smooth representations. -/
def BoundedEquivCompletion {p : ℕ} [Fact p.Prime] (R₁ R₂ : UnitarySmoothIrrep p) : Prop :=
  ∃ T : UniformSpace.Completion R₁.V ≃L[ℂ] UniformSpace.Completion R₂.V,
    ∀ g : GL2Padic p, ∀ x : UniformSpace.Completion R₁.V,
      T (completionOp R₁ g x) = completionOp R₂ g (T x)

/-- Bounded equivalence between the completion of a unitary smooth representation and a
Hilbert-irreducible representation. -/
def BoundedEquivWithCompletion {p : ℕ} [Fact p.Prime]
    (R : UnitarySmoothIrrep p) (H : HilbertIrrep p) : Prop :=
  ∃ T : UniformSpace.Completion R.V ≃L[ℂ] H.H,
    ∀ g : GL2Padic p, ∀ x : UniformSpace.Completion R.V,
      T (completionOp R g x) = H.π g (T x)

/-- Are both the forgetful map F : S_2 -> S_1 (which is surjective by definition of S_1)
and the completion map C : S_2 -> S_3 bijections? -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      (∀ R₁ R₂ : UnitarySmoothIrrep p, EquivRep R₁ R₂ → UnitaryEquivRep R₁ R₂) ∧
      (∀ R₁ R₂ : UnitarySmoothIrrep p, BoundedEquivCompletion R₁ R₂ → UnitaryEquivRep R₁ R₂) ∧
      (∀ H : HilbertIrrep p, ∃ R : UnitarySmoothIrrep p, BoundedEquivWithCompletion R H) := by
  sorry

end OMA.S_mo_101303

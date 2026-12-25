import OMAStatements.S_mo_419008
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_419008.main := by
  intro k _ A _ _ d η r hdη hleib
  have hchain : ∀ ω : A, d (η * ω) = η * d ω := by
    intro ω
    rw [hleib ω, hdη, zero_mul, zero_add, pow_mul, neg_one_sq, one_pow, one_smul]
  have hcoc : ∀ ω ∈ LinearMap.ker d, η * ω ∈ LinearMap.ker d := by
    intro ω hω
    simp only [LinearMap.mem_ker] at hω ⊢
    rw [hchain ω, hω, mul_zero]
  have hcob : ∀ ω ∈ LinearMap.range d, η * ω ∈ LinearMap.range d := by
    rintro ω ⟨α, rfl⟩
    exact ⟨η * α, hchain α⟩
  let mulKer : LinearMap.ker d →ₗ[k] LinearMap.ker d :=
    { toFun := fun ω ↦ ⟨η * ω.1, hcoc ω.1 ω.2⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add η x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (Algebra.mul_smul_comm c η x.1) }
  let B : Submodule k (LinearMap.ker d) := (LinearMap.range d).comap (LinearMap.ker d).subtype
  have hmapB : B ≤ B.comap mulKer := by
    intro ω hω
    change η * ω.1 ∈ LinearMap.range d
    exact hcob ω.1 hω
  let g := Submodule.mapQ B B mulKer hmapB
  exact ⟨hchain, hcoc, hcob, ⟨g, fun ω ↦ ⟨hcoc ω.1 ω.2, Submodule.mapQ_apply B B mulKer ω⟩⟩⟩

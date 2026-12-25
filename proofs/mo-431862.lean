import OMAStatements.S_mo_431862
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431862.main := by
  constructor
  · intro A P _ _ φ
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro k s
      ext
      · change 1 * (φ 1 s.left.1) = s.left.1 * (φ s.right 1)
        simp
      · change k * s.left.2 = s.left.2 * k
        exact mul_comm k s.left.2
      · change 1 * s.right = s.right * 1
        simp
    · intro a; rfl
    · intro s
      constructor
      · intro hs
        have h1 : s.right = 1 := hs
        exact ⟨s.left, SemidirectProduct.ext rfl h1⟩
      · rintro ⟨pk, rfl⟩
        rfl
  · intro G E _ _ σ
    refine ⟨{
      carrier := {e | ∀ g : G, σ g e = e}
      mul_mem' := fun {a b} ha hb g ↦ by rw [map_mul, ha g, hb g]
      one_mem' := fun g ↦ map_one (σ g)
      inv_mem' := fun {a} ha g ↦ by rw [map_inv, ha g] }, fun _ ↦ Iff.rfl⟩

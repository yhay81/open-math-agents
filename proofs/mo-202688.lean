import OMAStatements.S_mo_202688
import Mathlib.Tactic.Ring

open OMA.S_mo_202688

theorem OMA.solution : type_of% @OMA.S_mo_202688.main := by
  intro k _
  have hmem_range : ∀ z : DualNumber k, z ∈ LinearMap.range (mulEps k) ↔ z.fst = 0 := by
    intro z
    constructor
    · rintro ⟨w, rfl⟩
      change (0 : k) * w.fst = 0
      ring
    · intro hz
      refine ⟨TrivSqZeroExt.inl z.snd, ?_⟩
      apply TrivSqZeroExt.ext
      · change (0 : k) * z.snd = z.fst
        rw [hz]
        ring
      · change (0 : k) * 0 + 1 * z.snd = z.snd
        ring
  have hmem_ker_mul : ∀ z : DualNumber k, z ∈ LinearMap.ker (mulEps k) ↔ z.fst = 0 := by
    intro z
    constructor
    · intro hz
      have h2 := congrArg TrivSqZeroExt.snd hz
      change (0 : k) * z.snd + 1 * z.fst = 0 at h2
      simpa using h2
    · intro hz
      apply TrivSqZeroExt.ext
      · change (0 : k) * z.fst = 0
        ring
      · change (0 : k) * z.snd + 1 * z.fst = 0
        rw [hz]
        ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext z
    rw [hmem_range, hmem_ker_mul]
  · ext z
    rw [hmem_range]
    constructor
    · intro hz
      exact congrArg TrivialMod.mk hz
    · intro hz
      exact congrArg TrivialMod.val hz
  · intro x
    exact ⟨TrivSqZeroExt.inl x.val, rfl⟩
  · intro f
    refine LinearMap.ext fun z => congrArg TrivialMod.mk ?_
    change (f (DualNumber.eps * z)).val = (0 : k)
    have hsmul : DualNumber.eps * z = (DualNumber.eps : DualNumber k) • z := rfl
    rw [hsmul, f.map_smul]
    change (0 : k) * (f z).val = 0
    ring
  · refine ⟨{
      toFun := fun f => (f 1).val
      invFun := fun c =>
        { toFun := fun z => ⟨z.fst * c⟩
          map_add' := fun x y => congrArg TrivialMod.mk (by
            change (x.fst + y.fst) * c = x.fst * c + y.fst * c
            ring)
          map_smul' := fun r z => congrArg TrivialMod.mk (by
            change (r.fst * z.fst) * c = r.fst * (z.fst * c)
            ring) }
      left_inv := fun f => LinearMap.ext fun z => congrArg TrivialMod.mk (by
        have hz : z = z • (1 : DualNumber k) := (smul_eq_mul z 1).trans (mul_one z) |>.symm
        change z.fst * (f 1).val = (f z).val
        conv_rhs => rw [hz, f.map_smul]
        rfl)
      right_inv := fun c => by
        change (1 : k) * c = c
        ring }⟩
  · rintro ⟨s, hs⟩
    have h1 : (s ⟨1⟩).fst = 1 := congrArg TrivialMod.val (hs ⟨1⟩)
    have h0 : (DualNumber.eps : DualNumber k) • (⟨1⟩ : TrivialMod k) = (0 : TrivialMod k) :=
      congrArg TrivialMod.mk (by change (0 : k) * 1 = 0; ring)
    have hs0 : (DualNumber.eps : DualNumber k) • s ⟨1⟩ = 0 := by
      rw [← s.map_smul, h0, s.map_zero]
    have hsnd := congrArg TrivSqZeroExt.snd hs0
    change (0 : k) * (s ⟨1⟩).snd + 1 * (s ⟨1⟩).fst = 0 at hsnd
    rw [h1] at hsnd
    simp at hsnd

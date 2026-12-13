import OMAStatements.S_mo_322474
import Mathlib.Tactic.Abel

-- Problem: Cross-effect characterization of quadratic maps (MathOverflow 322474)
-- Upstream: statements/mo-322474.lean (declaration OMA.S_mo_322474.main)
-- Credit: @yhay81

open OMA.S_mo_322474 in
theorem OMA.solution : type_of% @OMA.S_mo_322474.main := by
  intro M N _ _ T hT0
  have hsym : ∀ x y : M, cr2 T x y = cr2 T y x := fun x y => by
    unfold cr2
    rw [add_comm x y]
    abel
  have hzeroR : ∀ x : M, cr2 T x 0 = 0 := fun x => by
    unfold cr2
    rw [add_zero, hT0]
    abel
  have hzeroL : ∀ y : M, cr2 T 0 y = 0 := fun y => by
    rw [hsym, hzeroR]
  have hdiff : ∀ x y z : M, cr2 T (x + y) z - cr2 T x z - cr2 T y z = cr3 T x y z := fun x y z => by
    unfold cr2 cr3
    abel
  have hiff : ((∀ x y z : M, cr2 T (x + y) z = cr2 T x z + cr2 T y z) ∧
      (∀ x y z : M, cr2 T x (y + z) = cr2 T x y + cr2 T x z)) ↔
      ∀ x y z : M, cr3 T x y z = 0 := by
    constructor
    · rintro ⟨hl, _⟩ x y z
      rw [← hdiff, hl x y z]
      abel
    · intro h3
      have hl : ∀ x y z : M, cr2 T (x + y) z = cr2 T x z + cr2 T y z := fun x y z => by
        have h := h3 x y z
        rw [← hdiff] at h
        have := congrArg (fun u => u + cr2 T x z + cr2 T y z) h
        simpa [sub_eq_add_neg, add_assoc] using this
      refine ⟨hl, fun x y z => ?_⟩
      rw [hsym x (y + z), hl y z x, hsym y x, hsym z x]
  refine ⟨hiff, ⟨hsym, hzeroR, hzeroL⟩, fun h3 n x => ?_⟩
  have hl := (hiff.2 h3).1
  have hcr2_nsmul : ∀ k : ℕ, cr2 T (k • x) x = k • cr2 T x x := by
    intro k
    induction k with
    | zero =>
      simp [hzeroL]
    | succ m ih =>
      rw [succ_nsmul, hl, ih, succ_nsmul]
  induction n with
  | zero =>
    simp [hT0]
  | succ m ih =>
    have hstep : T ((m + 1) • x) = T (m • x) + T x + cr2 T (m • x) x := by
      rw [succ_nsmul]
      unfold cr2
      abel
    rw [hstep, ih, hcr2_nsmul m, Nat.choose_succ_succ, Nat.choose_one_right,
      succ_nsmul, add_nsmul]
    abel

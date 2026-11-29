import Mathlib

/-! An affine filter for a weighted family of proper triples.
The evaluation equivalences are the event research branch's AffineSampling lemmas. -/
namespace Erdos142AffineThinning

open Finset
variable {F : Type*} [Field F] [Fintype F]

def ev (ab : F × F) (x : F) := ab.1*x+ab.2

def atOne (x : F) : (F × F) ≃ (F × F) where
  toFun u := (u.1,ev u x)
  invFun b := (b.1,b.2-b.1*x)
  left_inv := by intro u; ext <;> simp [ev]
  right_inv := by intro u; ext <;> simp [ev]

def atTwo (x y : F) (xy : x≠y) : (F × F) ≃ (F × F) where
  toFun u := (ev u x, ev u y)
  invFun w := let a := (w.2-w.1)/(y-x); (a,w.1-a*x)
  left_inv := by
    rintro ⟨a,b⟩
    have hy : y-x≠0 := sub_ne_zero.mpr xy.symm
    ext <;> dsimp [ev] <;> field_simp <;> ring
  right_inv := by
    rintro ⟨a,b⟩
    have hy : y-x≠0 := sub_ne_zero.mpr xy.symm
    ext <;> dsimp [ev] <;> field_simp <;> ring

theorem sum_one (x : F) (f : F → ℝ) :
    ∑ u : F × F, f (ev u x) = Fintype.card F * ∑ z : F, f z := by
  calc
    _ = ∑ w : F × F, f w.2 := (atOne x).sum_comp (fun w => f w.2)
    _ = _ := by simp [Fintype.sum_prod_type]

theorem sum_two {x y : F} (xy : x≠y) (f g : F → ℝ) :
    ∑ u : F × F, f (ev u x)*g (ev u y) = (∑ z : F, f z) * ∑ w : F, g w := by
  calc
    _ = ∑ w : F × F, f w.1 * g w.2 := (atTwo x y xy).sum_comp (fun w => f w.1 * g w.2)
    _ = _ := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]


variable [DecidableEq F]

/-- All directed progressions in the filter, including the constant ones. -/
def cyclicTriples (U : Finset F) : ℕ :=
  ((univ : Finset (F × F)).filter (fun ab =>
    ab.1 ∈ U ∧ ab.2 ∈ U ∧ 2 * ab.2 - ab.1 ∈ U)).card

theorem sum_three {x y z : F} (hxy : x ≠ y) (hz : z = 2*y-x)
    (U : Finset F) :
    ∑ u : F × F, (if ev u x ∈ U ∧ ev u y ∈ U ∧ ev u z ∈ U then (1:ℝ) else 0)
      = cyclicTriples U := by
  have affine (u : F × F) : ev u z = 2 * ev u y - ev u x := by
    rw [hz]; dsimp [ev]; ring
  simp_rw [affine]
  let score := fun ab : F × F =>
    if ab.1 ∈ U ∧ ab.2 ∈ U ∧ 2 * ab.2 - ab.1 ∈ U then (1:ℝ) else 0
  change ∑ u, score (atTwo x y hxy u) = _
  rw [(atTwo x y hxy).sum_comp score]
  simp only [score,cyclicTriples, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- No independence between different triples is required. -/
theorem affine_thin {α : Type*} [DecidableEq α] (X : Finset α)
    (E : Finset (α × α)) (endpt : α × α → α) (ι : α → F) (U : Finset F)
    (hX : ∀ e ∈ E, e.1 ∈ X ∧ e.2 ∈ X ∧ endpt e ∈ X)
    (hE : ∀ e ∈ E, ι e.1 ≠ ι e.2 ∧ ι (endpt e) = 2*ι e.2 - ι e.1)
    (c B : ℝ)
    (margin : (Fintype.card F : ℝ)^2 * B ≤
      Fintype.card F * (U.card:ℝ) * X.card - c * E.card * cyclicTriples U) :
    ∃ Y ⊆ X, B ≤ (Y.card:ℝ) -
      c * ((E.filter (fun e => e.1 ∈ Y ∧ e.2 ∈ Y ∧ endpt e ∈ Y)).card : ℝ) := by
  classical
  let Y := fun u : F × F => X.filter (fun x => ev u (ι x) ∈ U)
  let C := fun u : F × F =>
    (E.filter (fun e => e.1 ∈ Y u ∧ e.2 ∈ Y u ∧ endpt e ∈ Y u)).card
  have hsingle (x : α) :
      ∑ u : F × F, (if ev u (ι x) ∈ U then (1:ℝ) else 0) =
        (Fintype.card F:ℝ) * U.card := by
    convert sum_one (ι x) (fun z => if z ∈ U then (1:ℝ) else 0) using 1
    simp
  have hsize : ∑ u : F × F, ((Y u).card:ℝ) =
      (Fintype.card F:ℝ) * U.card * X.card := by
    simp only [Y, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm]
    simp only [hsingle, Finset.sum_const, nsmul_eq_mul]
    ring
  have hcount (u : F × F) :
      (C u:ℝ) = ∑ e ∈ E, if ev u (ι e.1) ∈ U ∧ ev u (ι e.2) ∈ U ∧
        ev u (ι (endpt e)) ∈ U then (1:ℝ) else 0 := by
    simp only [C, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨ha,hb,hd⟩ := hX e he
    simp [Y,ha,hb,hd]
  have hedges : ∑ u : F × F, (C u:ℝ) = (E.card:ℝ) * cyclicTriples U := by
    simp_rw [hcount]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _e ∈ E, (cyclicTriples U:ℝ) := by
        refine Finset.sum_congr rfl fun e he => ?_
        exact sum_three (hE e he).1 (hE e he).2 U
      _ = _ := by simp
  have compare : (∑ _u : F × F, B) ≤
      ∑ u : F × F, (((Y u).card:ℝ) - c * (C u:ℝ)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsize, hedges]
    simpa [Fintype.card_prod, pow_two, mul_assoc] using margin
  obtain ⟨u,_,hu⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty compare
  exact ⟨Y u,Finset.filter_subset ..,hu⟩

end Erdos142AffineThinning
#print axioms Erdos142AffineThinning.affine_thin

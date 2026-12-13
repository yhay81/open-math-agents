import OMAStatements.S_mo_112224
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

open OMA.S_mo_112224 CategoryTheory

namespace OMA.P_mo_112224

/-- The `G`-invariants of `H → ℤ` under right translation are canonically isomorphic
to `(H ⧸ G) → ℤ`. -/
def invariantsEquiv {H : Type} [Group H] (G : Subgroup H) :
    (prodIntRep G).ρ.invariants ≃ₗ[ℤ] ((H ⧸ G) → ℤ) where
  toFun f := Quotient.lift f.1 fun h₁ h₂ hrel => by
    have hmem : h₁⁻¹ * h₂ ∈ G := QuotientGroup.leftRel_apply.mp hrel
    have hinv := f.2 ⟨h₁⁻¹ * h₂, hmem⟩
    have h1 : f.1 (h₁ * (h₁⁻¹ * h₂)) = f.1 h₁ := congr_fun hinv h₁
    rw [mul_inv_cancel_left] at h1
    exact h1.symm
  map_add' _ _ := by
    funext q
    refine Quotient.inductionOn' q fun h => rfl
  map_smul' _ _ := by
    funext q
    refine Quotient.inductionOn' q fun h => rfl
  invFun φ := ⟨fun h => φ (QuotientGroup.mk h), fun g => by
    funext h
    change φ (QuotientGroup.mk (h * g.1)) = φ (QuotientGroup.mk h)
    congr 1
    rw [QuotientGroup.eq]
    simp [G.inv_mem g.2]⟩
  left_inv f := by
    apply Subtype.ext
    funext h
    rfl
  right_inv φ := by
    funext q
    refine Quotient.inductionOn' q fun h => rfl

/-- Coset representative `r(h) = Quotient.out (hG)` for `h : H`. -/
noncomputable def cosetRep {H : Type} [Group H] (G : Subgroup H) (h : H) : H :=
  Quotient.out (QuotientGroup.mk (s := G) h)

/-- The `G`-component `g_h = r(h)⁻¹ * h ∈ G` such that `r(h) * g_h = h`. -/
noncomputable def cosetShift {H : Type} [Group H] (G : Subgroup H) (h : H) : G :=
  ⟨(cosetRep G h)⁻¹ * h, by
    have hq : (QuotientGroup.mk (s := G) (cosetRep G h)) = QuotientGroup.mk (s := G) h :=
      Quotient.out_eq (QuotientGroup.mk (s := G) h)
    exact QuotientGroup.eq.mp hq⟩

theorem cosetRep_mul_shift {H : Type} [Group H] (G : Subgroup H) (h : H) :
    cosetRep G h * (cosetShift G h).1 = h := by
  simp [cosetShift]

theorem cosetRep_mul_mem {H : Type} [Group H] (G : Subgroup H) (h : H) (g : G) :
    cosetRep G (h * g.1) = cosetRep G h := by
  unfold cosetRep
  congr 1
  rw [QuotientGroup.eq]
  simp [G.inv_mem g.2]

theorem cosetShift_mul_mem {H : Type} [Group H] (G : Subgroup H) (h : H) (g : G) :
    cosetShift G (h * g.1) = cosetShift G h * g := by
  apply Subtype.ext
  change (cosetRep G (h * g.1))⁻¹ * (h * g.1) = (cosetRep G h)⁻¹ * h * g.1
  rw [cosetRep_mul_mem, mul_assoc]

theorem contractNth_zero_cons {α : Type*} {n : ℕ} (op : α → α → α)
    (a : α) (γ : Fin (n + 1) → α) :
    Fin.contractNth 0 op (Fin.cons a γ) = Fin.cons (op a (γ 0)) (fun i => γ i.succ) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [Fin.contractNth]
  · intro j
    simp [Fin.contractNth]

theorem contractNth_succ_cons {α : Type*} {n : ℕ} (op : α → α → α)
    (j : Fin (n + 1)) (a : α) (γ : Fin (n + 1) → α) :
    Fin.contractNth j.succ op (Fin.cons a γ) = Fin.cons a (Fin.contractNth j op γ) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [Fin.contractNth]
  · intro k
    simp only [Fin.cons_succ, Fin.contractNth]
    by_cases hlt : k.1 < j.1
    · simp [hlt]
    · by_cases heq : k.1 = j.1
      · simp [heq]
      · simp [hlt, heq]

theorem subsingleton_groupCohomology_succ {H : Type} [Group H] (G : Subgroup H) (n : ℕ) :
    Subsingleton (groupCohomology (prodIntRep G) (n + 1)) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  refine groupCohomology_induction_on x fun y => ?_
  let c : (Fin (n + 1) → G) → (prodIntRep G) := groupCohomology.iCocycles (prodIntRep G) (n + 1) y
  have hc : inhomogeneousCochains.d (prodIntRep G) (n + 1) c = 0 := by
    have hcomp := (groupCohomology.inhomogeneousCochains (prodIntRep G)).iCycles_d (n + 1) (n + 2)
    have hy := ConcreteCategory.congr_hom hcomp y
    rw [ConcreteCategory.comp_apply] at hy
    rw [groupCohomology.inhomogeneousCochains.d_def] at hy
    simpa [c, groupCohomology.iCocycles] using hy
  let b : (Fin n → G) → (prodIntRep G) :=
    fun γ h => c (Fin.cons (cosetShift G h) γ) (cosetRep G h)
  have hdb : inhomogeneousCochains.d (prodIntRep G) n b = c := by
    funext γ h
    let evalAt (h₀ : H) : (prodIntRep G) →ₗ[ℤ] ℤ :=
      { toFun := fun f => f h₀
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hc_at : evalAt (cosetRep G h)
        (inhomogeneousCochains.d (prodIntRep G) (n + 1) c (Fin.cons (cosetShift G h) γ)) = 0 := by
      rw [hc]
      rfl
    rw [inhomogeneousCochains.d_hom_apply, map_add, map_sum] at hc_at
    change evalAt h (inhomogeneousCochains.d (prodIntRep G) n b γ) = evalAt h (c γ)
    rw [inhomogeneousCochains.d_hom_apply, map_add, map_sum]
    rw [Fin.sum_univ_succ] at hc_at
    have hterm0 : evalAt (cosetRep G h) ((prodIntRep G).ρ (cosetShift G h)
        (c fun i => (Fin.cons (cosetShift G h) γ : Fin (n + 2) → G) i.succ)) = evalAt h (c γ) := by
      change c γ (cosetRep G h * (cosetShift G h).1) = c γ h
      rw [cosetRep_mul_shift]
    have hj0 : evalAt (cosetRep G h) ((-1 : ℤ) ^ ((0 : Fin (n + 2)).1 + 1) •
          c (Fin.contractNth 0 (· * ·) (Fin.cons (cosetShift G h) γ))) =
        -(evalAt h ((prodIntRep G).ρ (γ 0) (b fun i => γ i.succ))) := by
      rw [contractNth_zero_cons]
      change (-1 : ℤ) ^ 1 * c (Fin.cons (cosetShift G h * γ 0) fun i => γ i.succ) (cosetRep G h) =
        -(c (Fin.cons (cosetShift G (h * (γ 0).1)) fun i => γ i.succ) (cosetRep G (h * (γ 0).1)))
      rw [cosetRep_mul_mem, cosetShift_mul_mem]
      ring
    have hjsucc : ∑ j : Fin (n + 1),
        evalAt (cosetRep G h) ((-1 : ℤ) ^ ((j.succ : ℕ) + 1) •
            c (Fin.contractNth j.succ (· * ·) (Fin.cons (cosetShift G h) γ))) =
        -(∑ j : Fin (n + 1),
          evalAt h ((-1 : ℤ) ^ ((j : ℕ) + 1) • b (Fin.contractNth j (· * ·) γ))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [contractNth_succ_cons]
      change (-1 : ℤ) ^ (j.1 + 1 + 1) *
          c (Fin.cons (cosetShift G h) (Fin.contractNth j (· * ·) γ)) (cosetRep G h) =
        -((-1 : ℤ) ^ (j.1 + 1) *
          c (Fin.cons (cosetShift G h) (Fin.contractNth j (· * ·) γ)) (cosetRep G h))
      rw [pow_succ]
      ring
    have hzero' : evalAt h (c γ) +
        (-(evalAt h ((prodIntRep G).ρ (γ 0) (b fun i => γ i.succ))) +
          -(∑ j : Fin (n + 1),
            evalAt h ((-1 : ℤ) ^ ((j : ℕ) + 1) • b (Fin.contractNth j (· * ·) γ)))) = 0 := by
      rw [← hterm0, ← hj0, ← hjsucc]
      exact hc_at
    have hgoal : evalAt h ((prodIntRep G).ρ (γ 0) (b fun i => γ i.succ)) +
        ∑ j : Fin (n + 1),
          evalAt h ((-1 : ℤ) ^ ((j : ℕ) + 1) • b (Fin.contractNth j (· * ·) γ)) =
        evalAt h (c γ) := by
      linarith [hzero']
    exact hgoal
  have hy_eq : groupCohomology.toCocycles (prodIntRep G) n (n + 1) b = y := by
    have hinj : Function.Injective (groupCohomology.iCocycles (prodIntRep G) (n + 1)) :=
      (ModuleCat.mono_iff_injective (groupCohomology.iCocycles (prodIntRep G) (n + 1))).mp
        inferInstance
    apply hinj
    have hcomp := (groupCohomology.inhomogeneousCochains (prodIntRep G)).toCycles_i n (n + 1)
    have hb := ConcreteCategory.congr_hom hcomp b
    rw [ConcreteCategory.comp_apply, groupCohomology.inhomogeneousCochains.d_def] at hb
    change (groupCohomology.iCocycles (prodIntRep G) (n + 1))
        (groupCohomology.toCocycles (prodIntRep G) n (n + 1) b) = c
    rw [← hdb]
    exact hb
  rw [← hy_eq]
  have hzero := (groupCohomology.inhomogeneousCochains (prodIntRep G)).toCycles_comp_homologyπ
    n (n + 1)
  have hb0 := ConcreteCategory.congr_hom hzero b
  rw [ConcreteCategory.comp_apply] at hb0
  exact hb0

end OMA.P_mo_112224

theorem OMA.solution : type_of% @OMA.S_mo_112224.main := by
  intro H _ G
  refine ⟨⟨?_⟩, OMA.P_mo_112224.subsingleton_groupCohomology_succ G⟩
  exact (groupCohomology.H0Iso (prodIntRep G)).toLinearEquiv.trans
    (OMA.P_mo_112224.invariantsEquiv G)

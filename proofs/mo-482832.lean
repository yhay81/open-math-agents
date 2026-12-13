import OMAStatements.S_mo_482832
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Groupoid

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_482832.main := by
  intro G X _ _
  let F : OMA.S_mo_482832.HomotopyFiber G X ⥤ CategoryTheory.Discrete X :=
    { obj := fun p => CategoryTheory.Discrete.mk (p.g⁻¹ • p.x)
      map := fun {a b} ⟨h, hx, hg⟩ =>
        CategoryTheory.Discrete.eqToHom (by
          rw [← hx, ← hg, mul_inv_rev, mul_smul, inv_smul_smul])
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }
  let I : CategoryTheory.Discrete X ⥤ OMA.S_mo_482832.HomotopyFiber G X :=
    CategoryTheory.Discrete.functor (fun x => ⟨x, 1⟩)
  let hunit_hom : ∀ p : OMA.S_mo_482832.HomotopyFiber G X,
      p ⟶ (F ⋙ I).obj p :=
    fun p => ⟨p.g⁻¹, rfl, inv_mul_cancel p.g⟩
  let hunit_inv : ∀ p : OMA.S_mo_482832.HomotopyFiber G X,
      (F ⋙ I).obj p ⟶ p :=
    fun p => ⟨p.g, smul_inv_smul p.g p.x, mul_one p.g⟩
  let unitIso : 𝟭 (OMA.S_mo_482832.HomotopyFiber G X) ≅ F ⋙ I :=
    CategoryTheory.NatIso.ofComponents
      (fun p =>
        { hom := hunit_hom p
          inv := hunit_inv p
          hom_inv_id := Subtype.ext (by change p.g * p.g⁻¹ = 1; exact mul_inv_cancel p.g)
          inv_hom_id := Subtype.ext (by change p.g⁻¹ * p.g = 1; exact inv_mul_cancel p.g) })
      (by
        intro a b f
        have hI : ∀ {u v : CategoryTheory.Discrete X} (g : u ⟶ v),
            (I.map g).1 = 1 := by
          intro u v g
          have huv : u = v := CategoryTheory.Discrete.ext (CategoryTheory.Discrete.eq_of_hom g)
          subst huv
          rw [Subsingleton.elim g (𝟙 u), I.map_id]
          rfl
        apply Subtype.ext
        change b.g⁻¹ * f.1 = (I.map (F.map f)).1 * a.g⁻¹
        rw [hI (F.map f), one_mul]
        rcases f with ⟨h, _, hg⟩
        change b.g⁻¹ * h = a.g⁻¹
        rw [← hg, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one])
  let counitIso : I ⋙ F ≅ 𝟭 (CategoryTheory.Discrete X) :=
    CategoryTheory.NatIso.ofComponents
      (fun x => CategoryTheory.Discrete.eqToIso (by
        cases x with | mk xv =>
        change (1 : G)⁻¹ • xv = xv
        have h1 : (1 : G)⁻¹ = 1 := by rw [← mul_one (1 : G)⁻¹, inv_mul_cancel]
        rw [h1, one_smul]))
      (fun _ => Subsingleton.elim _ _)
  refine ⟨CategoryTheory.Equivalence.mk F I unitIso counitIso, ?_, ?_⟩
  · intro p; rfl
  · intro x; rfl

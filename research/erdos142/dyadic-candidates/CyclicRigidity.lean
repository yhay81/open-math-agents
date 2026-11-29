import CyclicColumnStructure
import ColumnRigidity

/-! Classification of all maximum p-AP-free subsets of ZMod (p^2). -/
namespace Erdos142CyclicRigidity
open Erdos142CyclicColumnStructure Erdos142CyclicColumnTranslation Erdos142CyclicPrimeSquare
open Erdos142PlaneBlocking Erdos142FiberCRT Finset

variable {p : ℕ} [Fact p.Prime]

private lemma sum_card (A : Finset (C p)) : (holes A).card+A.card=p^2 := by
  simp [holes,card_compl_add_card,C,ZMod.card]

private lemma sq : (p-1)^2+2*(p-1)+1=p^2 := by
  have hp := (Fact.out : p.Prime).pos
  calc
    _ = (p-1+1)^2 := by ring
    _ = _ := by rw [Nat.sub_add_cancel hp]

private lemma card_template (B : Finset (Plane p)) (t : F p) (f : F p → F p)
    (h : ∀ x y, (x,y)∈B ↔ x=t ∨ y=f x) : B.card=2*p-1 := by
  classical
  let L : Finset (Plane p) := {t} ×ˢ univ
  let R : Finset (Plane p) := (univ.erase t).image (fun x=>(x,f x))
  have hr (x y : F p) : (x,y)∈R ↔ x≠t ∧ y=f x := by
    simp [R,Prod.ext_iff,eq_comm]
  have eq : B=L ∪ R := by
    ext ⟨x,y⟩
    simp only [h,mem_union,hr,L,mem_product,mem_singleton,mem_univ,and_true]
    tauto
  have hd : Disjoint L R := by
    rw [disjoint_left]
    rintro ⟨x,y⟩ hl hr'
    have hx : x=t := (mem_singleton.mp (mem_product.mp hl).1)
    exact ((hr x y).mp hr').1 hx
  have hi : Function.Injective (fun x:F p=>(x,f x)) := fun _ _ e=>congrArg Prod.fst e
  rw [eq,card_union_of_disjoint hd]
  simp [L,R,card_image_of_injective _ hi,F,ZMod.card]
  have hp := (Fact.out : p.Prime).pos
  omega

theorem classify (A : Finset (C p)) :
    free p A ∧ A.card=(p-1)^2 ↔
      ∃ t : F p, ∃ f : F p → F p, ∀ x y, enc x y∉A ↔ x=t ∨ y=f x := by
  constructor
  · rintro ⟨ha,hc⟩
    have hp := (Fact.out : p.Prime).pos
    have H := sum_card A
    have E := sq (p:=p)
    have hb : (holes A).card=2*p-1 := by omega
    have hv (x:F p) : ∃ y:F p,(x,y)∈holes A := by
      obtain ⟨y,hy⟩ := (lines ha).1 x
      exact ⟨y,(mem_holes ..).mpr hy⟩
    have each := Erdos142ColumnRigidity.columns (holes A) hb hv (translated_lines ha)
    obtain ⟨t,f,h⟩ := extract _ hb each
    exact ⟨t,f,fun x y=>(mem_holes A x y).symm.trans (h x y)⟩
  · rintro ⟨t,f,h⟩
    refine ⟨template_free t f (fun x y ha=>?_),?_⟩
    · exact not_or.mp (fun H=>(h x y).mpr H ha)
    · have H := card_template (holes A) t f (fun x y=>(mem_holes A x y).trans (h x y))
      have hsum := sum_card A
      have hsq := sq (p:=p)
      have hp := (Fact.out : p.Prime).pos
      omega

end Erdos142CyclicRigidity
#print axioms Erdos142CyclicRigidity.classify

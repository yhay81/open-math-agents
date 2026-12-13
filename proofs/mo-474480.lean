import OMAStatements.S_mo_474480
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Maps.OpenQuotient

open Set Function
open OMA.S_mo_474480

namespace OMA_Helpers

section EquivariantCat

variable {G : Type} [Group G] {X : Type} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

omit [TopologicalSpace X] [ContinuousConstSMul G X] in
private lemma quotient_mk_smul (g : G) (x : X) :
    (Quotient.mk (MulAction.orbitRel G X) (g • x) : MulAction.orbitRel.Quotient G X) =
      Quotient.mk (MulAction.orbitRel G X) x :=
  Quotient.sound ⟨g, rfl⟩

private lemma isCategorical_image_of_isEquivariantCategorical {U : Set X}
    (hU : IsEquivariantCategorical G U) :
    IsCategorical (Quotient.mk (MulAction.orbitRel G X) '' U) := by
  rcases hU with ⟨hU_open, hU_inv, x₀, H, hH_cont, hH_eqv, hH0, hH1⟩
  let q : X → MulAction.orbitRel.Quotient G X := Quotient.mk (MulAction.orbitRel G X)
  have hq : IsOpenQuotientMap q := MulAction.isOpenQuotientMap_quotientMk
  let V : Set (MulAction.orbitRel.Quotient G X) := q '' U
  have hV_open : IsOpen V := hq.isOpenMap U hU_open
  let qU : U → V := fun x => ⟨q x.1, mem_image_of_mem q x.2⟩
  have hqU_surj : Surjective qU := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hqU_cont : Continuous qU :=
    (hq.continuous.comp continuous_subtype_val).subtype_mk _
  have hqU_open : IsOpenMap qU := by
    intro W hW
    have hW' : IsOpen (Subtype.val '' W) := hU_open.isOpenMap_subtype_val W hW
    have hEq : qU '' W = Subtype.val ⁻¹' (q '' (Subtype.val '' W)) := by
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.1, ⟨w, hw, rfl⟩, rfl⟩
      · rintro ⟨x, ⟨w, hw, rfl⟩, hxv⟩
        refine ⟨w, hw, ?_⟩
        exact Subtype.ext hxv
    rw [hEq]
    exact (hq.isOpenMap _ hW').preimage continuous_subtype_val
  have hqU : IsOpenQuotientMap qU := ⟨hqU_surj, hqU_cont, hqU_open⟩
  have hprod : IsOpenQuotientMap (Prod.map (id : unitInterval → unitInterval) qU) :=
    IsOpenQuotientMap.id.prodMap hqU
  let H' : unitInterval × V → MulAction.orbitRel.Quotient G X :=
    fun p => q (H (p.1, (hqU_surj p.2).choose))
  have hH'_comp : ∀ (t : unitInterval) (x : U), H' (t, qU x) = q (H (t, x)) := by
    intro t x
    dsimp [H']
    set x' : U := (hqU_surj (qU x)).choose
    have hx' : qU x' = qU x := (hqU_surj (qU x)).choose_spec
    have hrel : MulAction.orbitRel G X x'.1 x.1 :=
      Quotient.exact (congrArg Subtype.val hx')
    rcases hrel with ⟨g, hg⟩
    have hx'_eq : x' = ⟨g • x.1, hU_inv g x.1 x.2⟩ := Subtype.ext hg.symm
    rw [hx'_eq, hH_eqv g t x (hU_inv g x.1 x.2)]
    exact quotient_mk_smul g (H (t, x))
  have hH'_cont : Continuous H' := by
    rw [← hprod.continuous_comp_iff]
    have hfun : H' ∘ Prod.map (id : unitInterval → unitInterval) qU = fun p => q (H p) := by
      funext ⟨t, x⟩
      exact hH'_comp t x
    rw [hfun]
    exact hq.continuous.comp hH_cont
  refine ⟨hV_open, q x₀, H', hH'_cont, ?_, ?_⟩
  · intro v
    obtain ⟨x, rfl⟩ := hqU_surj v
    rw [hH'_comp 0 x, hH0 x]
  · intro v
    obtain ⟨x, rfl⟩ := hqU_surj v
    rw [hH'_comp 1 x]
    obtain ⟨g, hg⟩ := hH1 x
    rw [hg]
    exact quotient_mk_smul g x₀

end EquivariantCat

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_474480.main := by
  intro G _ X _ _ _
  apply le_sInf
  rintro k ⟨n, U, rfl, hU, hcov⟩
  apply sInf_le
  let q : X → MulAction.orbitRel.Quotient G X := Quotient.mk (MulAction.orbitRel G X)
  refine ⟨n, fun i => q '' U i, rfl, fun i => isCategorical_image_of_isEquivariantCategorical (hU i), ?_⟩
  rw [← image_iUnion, hcov, image_univ]
  exact Quotient.mk_surjective.range_eq

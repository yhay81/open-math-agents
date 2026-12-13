import OMAStatements.S_mo_272371
import Mathlib.Topology.Compactification.OnePoint.Basic

open OMA.S_mo_272371

theorem OMA.solution : type_of% @OMA.S_mo_272371.main := by
  classical
  intro X _ _ _ C hC hCne
  obtain ⟨c₀, hc₀⟩ := hCne
  let s := collapseSetoid C
  let toFun : OnePoint {x : X // x ∉ C} → Quotient s :=
    OnePoint.rec (Quotient.mk s c₀) (fun x => Quotient.mk s x.1)
  let rawInv : X → OnePoint {x : X // x ∉ C} :=
    fun x => if h : x ∈ C then OnePoint.infty else ((⟨x, h⟩ : {x : X // x ∉ C}) : OnePoint _)
  have hrawInv : ∀ x y : X, s.r x y → rawInv x = rawInv y := by
    rintro x y (rfl | ⟨hx, hy⟩)
    · rfl
    · simp [rawInv, hx, hy]
  let invFun : Quotient s → OnePoint {x : X // x ∉ C} := Quotient.lift rawInv hrawInv
  have hleft : Function.LeftInverse invFun toFun := by
    intro p
    induction p using OnePoint.rec with
    | infty =>
      change rawInv c₀ = OnePoint.infty
      simp [rawInv, hc₀]
    | coe x =>
      change rawInv x.1 = ((x : {x : X // x ∉ C}) : OnePoint _)
      simp [rawInv, x.2]
  have hright : Function.RightInverse invFun toFun := by
    intro q
    refine Quotient.inductionOn q fun x => ?_
    change toFun (rawInv x) = Quotient.mk s x
    by_cases hx : x ∈ C
    · simp only [rawInv, hx, dite_true]
      change Quotient.mk s c₀ = Quotient.mk s x
      exact Quotient.sound (Or.inr ⟨hc₀, hx⟩)
    · simp only [rawInv, hx, dite_false]
      rfl
  have hcont_to : Continuous toFun := by
    rw [continuous_def]
    intro U hU
    have hV : IsOpen (Quotient.mk s ⁻¹' U) := isOpen_coinduced.mp hU
    have hpre : ((↑) : {x : X // x ∉ C} → OnePoint _) ⁻¹' (toFun ⁻¹' U) =
        Subtype.val ⁻¹' (Quotient.mk s ⁻¹' U) := rfl
    by_cases hinf : (OnePoint.infty : OnePoint {x : X // x ∉ C}) ∈ toFun ⁻¹' U
    · rw [OnePoint.isOpen_iff_of_mem' hinf, hpre]
      refine ⟨?_, hV.preimage continuous_subtype_val⟩
      have hCsub : C ⊆ Quotient.mk s ⁻¹' U := by
        intro c hc
        have hce : Quotient.mk s c = Quotient.mk s c₀ := Quotient.sound (Or.inr ⟨hc, hc₀⟩)
        change Quotient.mk s c ∈ U
        rw [hce]
        exact hinf
      have hK : IsCompact (Quotient.mk s ⁻¹' U)ᶜ := hV.isClosed_compl.isCompact
      have hsub : (Quotient.mk s ⁻¹' U)ᶜ ⊆ Set.range (Subtype.val : {x : X // x ∉ C} → X) := by
        intro x hx
        exact ⟨⟨x, fun hxC => hx (hCsub hxC)⟩, rfl⟩
      rw [← Set.preimage_compl]
      exact (Topology.IsInducing.subtypeVal.isCompact_preimage_iff hsub).mpr hK
    · rw [OnePoint.isOpen_iff_of_notMem hinf, hpre]
      exact hV.preimage continuous_subtype_val
  have hcont_inv : Continuous invFun := by
    refine continuous_quot_lift _ ?_
    rw [continuous_def]
    intro W hW
    by_cases hinf : (OnePoint.infty : OnePoint {x : X // x ∉ C}) ∈ W
    · have hcomp : IsCompact (((↑) : {x : X // x ∉ C} → OnePoint _) ⁻¹' W)ᶜ :=
        ((OnePoint.isOpen_iff_of_mem' hinf).mp hW).1
      have hcompl_eq : (rawInv ⁻¹' W)ᶜ =
          Subtype.val '' (((↑) : {x : X // x ∉ C} → OnePoint _) ⁻¹' W)ᶜ := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_image, Subtype.exists]
        constructor
        · intro hx
          have hxC : x ∉ C := by
            intro hxc
            apply hx
            simpa [rawInv, hxc] using hinf
          refine ⟨x, hxC, ?_, rfl⟩
          simpa [rawInv, hxC] using hx
        · rintro ⟨y, hyC, hyW, rfl⟩
          simpa [rawInv, hyC] using hyW
      rw [← isClosed_compl_iff, hcompl_eq]
      exact (hcomp.image continuous_subtype_val).isClosed
    · have hW0 : IsOpen (((↑) : {x : X // x ∉ C} → OnePoint _) ⁻¹' W) :=
        (OnePoint.isOpen_iff_of_notMem hinf).mp hW
      rw [isOpen_induced_iff] at hW0
      rcases hW0 with ⟨V, hV, hVW⟩
      have heq : rawInv ⁻¹' W = V ∩ Cᶜ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff]
        by_cases hxC : x ∈ C
        · simp [rawInv, hxC, hinf]
        · have hxmem : (⟨x, hxC⟩ : {x : X // x ∉ C}) ∈
              ((↑) : {x : X // x ∉ C} → OnePoint _) ⁻¹' W ↔ x ∈ V := by
            rw [← hVW]
            rfl
          simpa [rawInv, hxC] using hxmem
      rw [heq]
      exact hV.inter hC.isOpen_compl
  exact ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := hleft
    right_inv := hright
    continuous_toFun := hcont_to
    continuous_invFun := hcont_inv
  }⟩

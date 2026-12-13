import OMAStatements.S_mo_334211
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334211.main) := by
  intro h
  let X := Set.Icc (0 : ℝ) 1
  let x0 : X := ⟨0, le_rfl, zero_le_one⟩
  let x1 : X := ⟨1, zero_le_one, le_rfl⟩
  have hprop := h X ∅ {x0} isClosed_empty isClosed_singleton (Set.empty_subset _)
  have hK : IsCompact (Set.univ : Set ↥((∅ : Set X)ᶜ)) := by
    rw [← isCompact_iff_isCompact_univ, Set.compl_empty]
    exact isCompact_univ
  have hpre : IsCompact (Set.univ : Set ↥(({x0} : Set X)ᶜ)) :=
    hprop.isCompact_preimage hK
  have hcomp : IsCompact (({x0} : Set X)ᶜ) := isCompact_iff_isCompact_univ.mpr hpre
  have hclopen : IsClopen (({x0} : Set X)ᶜ) := ⟨hcomp.isClosed, isClosed_singleton.isOpen_compl⟩
  haveI : PreconnectedSpace X :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  rcases isClopen_iff.mp hclopen with hemp | huniv
  · have hx1 : x1 ∈ (({x0} : Set X)ᶜ) := by
      intro hx
      have hval : (1 : ℝ) = 0 := congrArg Subtype.val hx
      exact one_ne_zero hval
    rw [hemp] at hx1
    exact hx1
  · have hx0 : x0 ∈ (({x0} : Set X)ᶜ) := by
      rw [huniv]
      trivial
    exact hx0 rfl

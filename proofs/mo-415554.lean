import OMAStatements.S_mo_415554

open Topology

namespace OMA_Helpers

open OMA.S_mo_415554

def subsetMultufoldAtlas (n : ℕ) (S : Set (Fin n → ℝ)) : MultufoldAtlas S where
  ι := PUnit
  chart _ :=
    { dim := n
      source := Set.univ
      isOpen_source := isOpen_univ
      target := S
      toHomeomorph := Homeomorph.Set.univ S }
  covers x := ⟨PUnit.unit, Set.mem_univ x⟩
  smooth_transition _ _ :=
    ⟨Set.univ, Set.univ, id, isOpen_univ, isOpen_univ, contDiffOn_id,
      fun _ _ _ => ⟨Set.mem_univ _, rfl, Set.mem_univ _⟩⟩

lemma overlap_dim_eq {X : Type} [TopologicalSpace X] (A : OpenChartAtlas X)
    (i j : A.ι) (x : X) (hi : x ∈ (A.chart i).source) (hj : x ∈ (A.chart j).source) :
    (A.chart i).dim = (A.chart j).dim := by
  let ci := A.chart i
  let cj := A.chart j
  obtain ⟨F, hF⟩ := A.diff_transition i j
  obtain ⟨G, hG⟩ := A.diff_transition j i
  let p : Fin ci.dim → ℝ := (ci.toHomeomorph ⟨x, hi⟩).1
  let q : Fin cj.dim → ℝ := (cj.toHomeomorph ⟨x, hj⟩).1
  have hFp : F p = q := (hF x hi hj).2 x hi hj
  have hGq : G q = p := (hG x hj hi).2 x hj hi
  have hdiffF : DifferentiableAt ℝ F p := (hF x hi hj).1
  have hdiffG : DifferentiableAt ℝ G q := (hG x hj hi).1
  have hGF_ev : (G ∘ F) =ᶠ[𝓝 p] id := by
    let U : Set ci.source := {y : ci.source | y.1 ∈ cj.source}
    have hUopen : IsOpen U := cj.isOpen_source.preimage continuous_subtype_val
    let V : Set ci.target := ci.toHomeomorph.symm ⁻¹' U
    have hVopen : IsOpen V := hUopen.preimage ci.toHomeomorph.continuous_invFun
    let W : Set (Fin ci.dim → ℝ) := Subtype.val '' V
    have hWopen : IsOpen W := (A.isOpen_target i).isOpenMap_subtype_val V hVopen
    have hpW : p ∈ W := by
      refine ⟨ci.toHomeomorph ⟨x, hi⟩, ?_, rfl⟩
      show (ci.toHomeomorph.symm (ci.toHomeomorph ⟨x, hi⟩)).1 ∈ cj.source
      simpa using hj
    filter_upwards [hWopen.mem_nhds hpW] with z hz
    rcases hz with ⟨⟨z', hz't⟩, hz'V, rfl⟩
    let y : ci.source := ci.toHomeomorph.symm ⟨z', hz't⟩
    have hyj : y.1 ∈ cj.source := hz'V
    have hy_eq : (ci.toHomeomorph y).1 = z' := by
      simp [y]
    change G (F z') = z'
    rw [← hy_eq, (hF x hi hj).2 y.1 y.2 hyj, (hG x hj hi).2 y.1 hyj y.2]
  have hFG_ev : (F ∘ G) =ᶠ[𝓝 q] id := by
    let U : Set cj.source := {y : cj.source | y.1 ∈ ci.source}
    have hUopen : IsOpen U := ci.isOpen_source.preimage continuous_subtype_val
    let V : Set cj.target := cj.toHomeomorph.symm ⁻¹' U
    have hVopen : IsOpen V := hUopen.preimage cj.toHomeomorph.continuous_invFun
    let W : Set (Fin cj.dim → ℝ) := Subtype.val '' V
    have hWopen : IsOpen W := (A.isOpen_target j).isOpenMap_subtype_val V hVopen
    have hqW : q ∈ W := by
      refine ⟨cj.toHomeomorph ⟨x, hj⟩, ?_, rfl⟩
      show (cj.toHomeomorph.symm (cj.toHomeomorph ⟨x, hj⟩)).1 ∈ ci.source
      simpa using hi
    filter_upwards [hWopen.mem_nhds hqW] with z hz
    rcases hz with ⟨⟨z', hz't⟩, hz'V, rfl⟩
    let y : cj.source := cj.toHomeomorph.symm ⟨z', hz't⟩
    have hyi : y.1 ∈ ci.source := hz'V
    have hy_eq : (cj.toHomeomorph y).1 = z' := by
      simp [y]
    change F (G z') = z'
    rw [← hy_eq, (hG x hj hi).2 y.1 y.2 hyi, (hF x hi hj).2 y.1 hyi y.2]
  have hcompGF : (fderiv ℝ G q).comp (fderiv ℝ F p) = ContinuousLinearMap.id ℝ (Fin ci.dim → ℝ) := by
    have h1 : HasFDerivAt (G ∘ F) ((fderiv ℝ G q).comp (fderiv ℝ F p)) p := by
      rw [← hFp]
      exact (hFp.symm ▸ hdiffG).hasFDerivAt.comp p hdiffF.hasFDerivAt
    have h2 : HasFDerivAt (G ∘ F) (ContinuousLinearMap.id ℝ (Fin ci.dim → ℝ)) p :=
      (hasFDerivAt_id p).congr_of_eventuallyEq hGF_ev
    exact h1.unique h2
  have hcompFG : (fderiv ℝ F p).comp (fderiv ℝ G q) = ContinuousLinearMap.id ℝ (Fin cj.dim → ℝ) := by
    have h1 : HasFDerivAt (F ∘ G) ((fderiv ℝ F p).comp (fderiv ℝ G q)) q := by
      rw [← hGq]
      exact (hGq.symm ▸ hdiffF).hasFDerivAt.comp q hdiffG.hasFDerivAt
    have h2 : HasFDerivAt (F ∘ G) (ContinuousLinearMap.id ℝ (Fin cj.dim → ℝ)) q :=
      (hasFDerivAt_id q).congr_of_eventuallyEq hFG_ev
    exact h1.unique h2
  let e : (Fin ci.dim → ℝ) ≃ₗ[ℝ] (Fin cj.dim → ℝ) :=
    { toLinearMap := (fderiv ℝ F p).toLinearMap
      invFun := fderiv ℝ G q
      left_inv := fun v => by
        have := congrArg (fun L : (Fin ci.dim → ℝ) →L[ℝ] (Fin ci.dim → ℝ) => L v) hcompGF
        simpa using this
      right_inv := fun v => by
        have := congrArg (fun L : (Fin cj.dim → ℝ) →L[ℝ] (Fin cj.dim → ℝ) => L v) hcompFG
        simpa using this }
  have hrank := e.finrank_eq
  simpa [Module.finrank_fin_fun] using hrank

lemma connected_dim_eq {X : Type} [TopologicalSpace X] [ConnectedSpace X]
    (A : OpenChartAtlas X) (i j : A.ι)
    (hi : (A.chart i).source.Nonempty) (hj : (A.chart j).source.Nonempty) :
    (A.chart i).dim = (A.chart j).dim := by
  let d : ℕ := (A.chart i).dim
  let S : Set X := {x : X | ∃ k : A.ι, x ∈ (A.chart k).source ∧ (A.chart k).dim = d}
  have hSopen : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro x ⟨k, hxk, hkd⟩
    exact ⟨(A.chart k).source, fun y hy => ⟨k, hy, hkd⟩, (A.chart k).isOpen_source, hxk⟩
  have hScopen : IsOpen Sᶜ := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨k, hxk⟩ := A.covers x
    refine ⟨(A.chart k).source, fun y hy ⟨m, hym, hmd⟩ => ?_, (A.chart k).isOpen_source, hxk⟩
    have hkm : (A.chart k).dim = (A.chart m).dim := overlap_dim_eq A k m y hy hym
    exact hx ⟨k, hxk, hkm.trans hmd⟩
  have hSclopen : IsClopen S := ⟨isOpen_compl_iff.mp hScopen, hSopen⟩
  have hSne : S.Nonempty := by
    obtain ⟨x, hx⟩ := hi
    exact ⟨x, i, hx, rfl⟩
  have hSuniv : S = Set.univ :=
    (isClopen_iff.mp hSclopen).resolve_left hSne.ne_empty
  obtain ⟨y, hy⟩ := hj
  have hyS : y ∈ S := hSuniv.symm ▸ Set.mem_univ y
  obtain ⟨k, hyk, hkd⟩ := hyS
  exact hkd.symm.trans (overlap_dim_eq A k j y hyk hy)

end OMA_Helpers

open OMA_Helpers OMA.S_mo_415554 in
theorem OMA.solution : type_of% @OMA.S_mo_415554.main :=
  ⟨fun n S => ⟨subsetMultufoldAtlas n S⟩,
   fun _ _ A => ⟨overlap_dim_eq A, fun {_} => connected_dim_eq A⟩⟩

import OMAStatements.S_mo_230603

open Filter Set Topology
open OMA.S_mo_230603

namespace OMA_Helpers

section LocalLift

variable {M Mt E F Γ : Type} [TopologicalSpace M] [TopologicalSpace Mt]
  [Nonempty E] [Group Γ] [MulAction Γ Mt] [ContinuousConstSMul Γ Mt]

open Classical in
private noncomputable def localPush (e : OpenPartialHomeomorph Mt M) (st : Mt → E) : M → E :=
  fun y => if y ∈ e.target then st (e.symm y) else Classical.arbitrary E

omit [Group Γ] [MulAction Γ Mt] [ContinuousConstSMul Γ Mt] in
private lemma localPush_eventuallyEq {p : Mt → M}
    {e₁ e₂ : OpenPartialHomeomorph Mt M} {x : Mt}
    (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source)
    (hp₁ : p = e₁) (hp₂ : p = e₂)
    {st₁ st₂ : Mt → E} (hst : st₁ =ᶠ[𝓝 x] st₂) :
    localPush e₁ st₁ =ᶠ[𝓝 (p x)] localPush e₂ st₂ := by
  obtain ⟨W, hW_eq, hW_open, hxW⟩ := eventually_nhds_iff.mp hst
  let U : Set Mt := W ∩ e₁.source ∩ e₂.source
  have hU_open : IsOpen U := (hW_open.inter e₁.open_source).inter e₂.open_source
  have hxU : x ∈ U := ⟨⟨hxW, hx₁⟩, hx₂⟩
  let V : Set M := e₁.target ∩ e₁.symm ⁻¹' U
  have hV_open : IsOpen V :=
    e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target hU_open
  have hpxV : p x ∈ V := by
    refine ⟨?_, ?_⟩
    · rw [hp₁]
      exact e₁.map_source hx₁
    · show e₁.symm (p x) ∈ U
      rw [hp₁, e₁.left_inv hx₁]
      exact hxU
  refine eventually_nhds_iff.mpr ⟨V, ?_, hV_open, hpxV⟩
  intro y ⟨hy₁, hyU⟩
  set z : Mt := e₁.symm y
  have hzW : z ∈ W := hyU.1.1
  have hz₁ : z ∈ e₁.source := hyU.1.2
  have hz₂ : z ∈ e₂.source := hyU.2
  have he₁z : e₁ z = y := e₁.right_inv hy₁
  have he₂z : e₂ z = y := by
    have h12 : e₂ z = e₁ z := by
      rw [← congrFun hp₂ z, congrFun hp₁ z]
    rw [h12, he₁z]
  have hy₂ : y ∈ e₂.target := by
    rw [← he₂z]
    exact e₂.map_source hz₂
  have hsymm₂ : e₂.symm y = z := by
    rw [← he₂z]
    exact e₂.left_inv hz₂
  simp only [localPush, hy₁, hy₂, ↓reduceIte]
  rw [hsymm₂]
  exact hW_eq z hzW

omit [Group Γ] [MulAction Γ Mt] [ContinuousConstSMul Γ Mt] in
private lemma localPush_comp_eventuallyEq {p : Mt → M}
    {e : OpenPartialHomeomorph Mt M} {x : Mt}
    (hx : x ∈ e.source) (hp : p = e) (s : M → E) :
    localPush e (s ∘ p) =ᶠ[𝓝 (p x)] s := by
  have hpx : p x ∈ e.target := by
    rw [hp]
    exact e.map_source hx
  refine eventually_nhds_iff.mpr ⟨e.target, ?_, e.open_target, hpx⟩
  intro y hy
  simp only [localPush, hy, ↓reduceIte, Function.comp_apply]
  rw [hp, e.right_inv hy]

omit [Group Γ] [MulAction Γ Mt] [ContinuousConstSMul Γ Mt] in
private lemma comp_localPush_eventuallyEq {p : Mt → M}
    {e : OpenPartialHomeomorph Mt M} {x : Mt}
    (hx : x ∈ e.source) (hp : p = e) (st : Mt → E) :
    (localPush e st) ∘ p =ᶠ[𝓝 x] st := by
  refine eventually_nhds_iff.mpr ⟨e.source, ?_, e.open_source, hx⟩
  intro z hz
  have htz : p z ∈ e.target := by
    rw [hp]
    exact e.map_source hz
  simp only [Function.comp_apply, localPush, htz, ↓reduceIte]
  rw [hp, e.left_inv hz]

end LocalLift

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_230603.main := by
  intro M Mt E F Γ _ _ _ _ _ _ p hp hdeck D hD
  have hchart : ∀ x : Mt, ∃ e : OpenPartialHomeomorph Mt M, x ∈ e.source ∧ p = e :=
    fun x => hp.isLocalHomeomorphOn x (Set.mem_univ x)
  let chart (x : Mt) : OpenPartialHomeomorph Mt M := (hchart x).choose
  have hchart_mem (x : Mt) : x ∈ (chart x).source := (hchart x).choose_spec.1
  have hchart_eq (x : Mt) : p = chart x := (hchart x).choose_spec.2
  let Dt : (Mt → E) → (Mt → F) := fun st x => D (localPush (chart x) st) (p x)
  have hDt_chart : ∀ (e : OpenPartialHomeomorph Mt M) (x : Mt),
      x ∈ e.source → p = e → ∀ st : Mt → E, Dt st x = D (localPush e st) (p x) := by
    intro e x hxe hpe st
    exact hD _ _ (p x) (localPush_eventuallyEq (hchart_mem x) hxe (hchart_eq x) hpe Filter.EventuallyEq.rfl)
  have hDt_local : IsLocalOp Dt := by
    intro st₁ st₂ x hst
    exact hD _ _ (p x) (localPush_eventuallyEq (hchart_mem x) (hchart_mem x) (hchart_eq x) (hchart_eq x) hst)
  have hDt_lift : ∀ s : M → E, Dt (s ∘ p) = D s ∘ p := by
    intro s
    funext x
    exact hD _ _ (p x) (localPush_comp_eventuallyEq (hchart_mem x) (hchart_eq x) s)
  have hDt_eqv : ∀ (g : Γ) (st : Mt → E) (x : Mt),
      Dt (fun y => st (g • y)) x = Dt st (g • x) := by
    intro g st x
    let e : OpenPartialHomeomorph Mt M := chart (g • x)
    have hgx : g • x ∈ e.source := hchart_mem (g • x)
    have hpe : p = e := hchart_eq (g • x)
    let ψ : Mt ≃ₜ Mt := Homeomorph.smul g
    let e' : OpenPartialHomeomorph Mt M := ψ.toOpenPartialHomeomorph.trans e
    have hx' : x ∈ e'.source := by
      show x ∈ ψ.toOpenPartialHomeomorph.source ∧ ψ x ∈ e.source
      exact ⟨Set.mem_univ x, hgx⟩
    have hpe' : p = e' := by
      funext z
      show p z = e (g • z)
      rw [← hdeck g z, hpe]
    have hpush_eq : localPush e' (fun y => st (g • y)) = localPush e st := by
      funext y
      have htarget : e'.target = e.target := by
        ext w
        simp [e', ψ]
      by_cases hy : y ∈ e.target
      · have hy' : y ∈ e'.target := htarget.symm ▸ hy
        simp only [localPush, hy, hy', ↓reduceIte]
        have hsymm : g • e'.symm y = e.symm y := by
          show g • (g⁻¹ • e.symm y) = e.symm y
          simp
        rw [hsymm]
      · have hy' : y ∉ e'.target := htarget.symm ▸ hy
        simp only [localPush, hy, hy', ↓reduceIte]
    rw [hDt_chart e' x hx' hpe', hpush_eq, ← hdeck g x]
  refine ⟨Dt, ⟨hDt_local, hDt_lift, hDt_eqv⟩, ?_⟩
  intro Dt' ⟨hDt'_local, hDt'_lift, _⟩
  funext st x
  let s : M → E := localPush (chart x) st
  have hcomp : s ∘ p =ᶠ[𝓝 x] st := comp_localPush_eventuallyEq (hchart_mem x) (hchart_eq x) st
  calc Dt' st x = Dt' (s ∘ p) x := (hDt'_local (s ∘ p) st x hcomp).symm
    _ = D s (p x) := congrFun (hDt'_lift s) x
    _ = Dt st x := rfl

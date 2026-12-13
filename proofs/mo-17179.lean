import OMAStatements.S_mo_17179
import Mathlib.Topology.Algebra.Group.Basic

open Set Topology
open OMA.S_mo_17179

namespace OMA_Helpers

section PrincipalBundleIso

variable {G P₁ P₂ B : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P₁] [TopologicalSpace P₂] [TopologicalSpace B]
  [MulAction G P₁] [MulAction G P₂]

omit [Group G] [IsTopologicalGroup G] [MulAction G P₁] in
private lemma phi_symm_proj {p : P₁ → B} {U : Set B}
    (φ : (p ⁻¹' U) ≃ₜ U × G) (hproj : ∀ x : p ⁻¹' U, (φ x).1.1 = p x.1)
    (u : U) (g : G) : p (φ.symm (u, g)).1 = u.1 := by
  have h := hproj (φ.symm (u, g))
  rw [φ.apply_symm_apply] at h
  exact h.symm

omit [IsTopologicalGroup G] in
private lemma smul_eq_phi_symm {p : P₁ → B} (hinv : ∀ (g : G) (x : P₁), p (g • x) = p x)
    {U : Set B} (φ : (p ⁻¹' U) ≃ₜ U × G)
    (heqv : ∀ (g : G) (x : p ⁻¹' U) (hx : g • x.1 ∈ p ⁻¹' U),
      φ ⟨g • x.1, hx⟩ = ((φ x).1, g * (φ x).2))
    (u : U) (g : G) :
    g • (φ.symm (u, 1)).1 = (φ.symm (u, g)).1 := by
  have hx₀ : (φ.symm (u, 1)).1 ∈ p ⁻¹' U := (φ.symm (u, 1)).2
  have hgx₀ : g • (φ.symm (u, 1)).1 ∈ p ⁻¹' U := by
    show p (g • (φ.symm (u, 1)).1) ∈ U
    rw [hinv]
    exact hx₀
  have h1 : φ ⟨g • (φ.symm (u, 1)).1, hgx₀⟩ = (u, g) := by
    rw [heqv g (φ.symm (u, 1)) hgx₀, φ.apply_symm_apply]
    simp
  have h2 : (⟨g • (φ.symm (u, 1)).1, hgx₀⟩ : p ⁻¹' U) = φ.symm (u, g) :=
    φ.injective (by rw [h1, φ.apply_symm_apply])
  exact congrArg Subtype.val h2

private lemma local_inverse {p₁ : P₁ → B} {p₂ : P₂ → B}
    (hp₁ : IsPrincipalBundle G p₁) (hp₂ : IsPrincipalBundle G p₂)
    {f : P₁ → P₂} (hf_cont : Continuous f)
    (hf_proj : ∀ x : P₁, p₂ (f x) = p₁ x)
    (hf_eqv : ∀ (g : G) (x : P₁), f (g • x) = g • f x)
    (b : B) :
    ∃ (U : Set B) (_ : IsOpen U) (_ : b ∈ U) (s : (p₂ ⁻¹' U) → P₁),
      Continuous s ∧ (∀ y : p₂ ⁻¹' U, f (s y) = y.1) := by
  rcases hp₁ with ⟨_, hp₁_inv, hp₁_triv⟩
  rcases hp₂ with ⟨hp₂_cont, hp₂_inv, hp₂_triv⟩
  obtain ⟨U₁, hU₁_open, hbU₁, φ₁, hφ₁_proj, hφ₁_eqv⟩ := hp₁_triv b
  obtain ⟨U₂, hU₂_open, hbU₂, φ₂, hφ₂_proj, hφ₂_eqv⟩ := hp₂_triv b
  let U : Set B := U₁ ∩ U₂
  have hU_open : IsOpen U := hU₁_open.inter hU₂_open
  have hbU : b ∈ U := ⟨hbU₁, hbU₂⟩
  let toU₁ : (p₂ ⁻¹' U) → U₁ := fun y => ⟨p₂ y.1, y.2.1⟩
  have htoU₁_cont : Continuous toU₁ :=
    (hp₂_cont.comp continuous_subtype_val).subtype_mk _
  let toP₂U₂ : (p₂ ⁻¹' U) → (p₂ ⁻¹' U₂) := fun y => ⟨y.1, y.2.2⟩
  have htoP₂U₂_cont : Continuous toP₂U₂ :=
    Continuous.subtype_mk continuous_subtype_val _
  let x₀ : (p₂ ⁻¹' U) → (p₁ ⁻¹' U₁) := fun y => φ₁.symm (toU₁ y, 1)
  have hx₀_cont : Continuous x₀ :=
    φ₁.continuous_symm.comp (htoU₁_cont.prodMk continuous_const)
  have hfx₀_mem : ∀ y : p₂ ⁻¹' U, f (x₀ y).1 ∈ p₂ ⁻¹' U₂ := by
    intro y
    show p₂ (f (x₀ y).1) ∈ U₂
    rw [hf_proj, phi_symm_proj φ₁ hφ₁_proj]
    exact y.2.2
  let fx₀ : (p₂ ⁻¹' U) → (p₂ ⁻¹' U₂) := fun y => ⟨f (x₀ y).1, hfx₀_mem y⟩
  have hfx₀_cont : Continuous fx₀ :=
    (hf_cont.comp (Continuous.comp continuous_subtype_val hx₀_cont)).subtype_mk _
  let α : (p₂ ⁻¹' U) → G := fun y => (φ₂ (fx₀ y)).2
  have hα_cont : Continuous α := continuous_snd.comp (φ₂.continuous.comp hfx₀_cont)
  let gFun : (p₂ ⁻¹' U) → G := fun y => (φ₂ (toP₂U₂ y)).2
  have hgFun_cont : Continuous gFun := continuous_snd.comp (φ₂.continuous.comp htoP₂U₂_cont)
  let s : (p₂ ⁻¹' U) → P₁ := fun y => (φ₁.symm (toU₁ y, gFun y * (α y)⁻¹)).1
  have hs_cont : Continuous s :=
    Continuous.comp continuous_subtype_val
      (φ₁.continuous_symm.comp (htoU₁_cont.prodMk (hgFun_cont.mul hα_cont.inv)))
  refine ⟨U, hU_open, hbU, s, hs_cont, ?_⟩
  intro y
  have hs_eq : s y = (gFun y * (α y)⁻¹) • (x₀ y).1 :=
    (smul_eq_phi_symm hp₁_inv φ₁ hφ₁_eqv (toU₁ y) (gFun y * (α y)⁻¹)).symm
  have hfs_mem : f (s y) ∈ p₂ ⁻¹' U₂ := by
    show p₂ (f (s y)) ∈ U₂
    rw [hs_eq, hf_eqv, hp₂_inv]
    exact hfx₀_mem y
  have hφ₂_eq : φ₂ ⟨f (s y), hfs_mem⟩ = φ₂ (toP₂U₂ y) := by
    have h1 : (⟨f (s y), hfs_mem⟩ : p₂ ⁻¹' U₂) =
        ⟨(gFun y * (α y)⁻¹) • (fx₀ y).1, by rw [← hf_eqv, ← hs_eq]; exact hfs_mem⟩ := by
      apply Subtype.ext
      show f (s y) = (gFun y * (α y)⁻¹) • f (x₀ y).1
      rw [hs_eq, hf_eqv]
    rw [h1, hφ₂_eqv (gFun y * (α y)⁻¹) (fx₀ y)]
    apply Prod.ext
    · apply Subtype.ext
      rw [hφ₂_proj (fx₀ y), hφ₂_proj (toP₂U₂ y)]
      show p₂ (f (x₀ y).1) = p₂ y.1
      rw [hf_proj, phi_symm_proj φ₁ hφ₁_proj]
    · simp only [α, gFun, mul_assoc, inv_mul_cancel, mul_one]
  exact congrArg Subtype.val (φ₂.injective hφ₂_eq)

omit [IsTopologicalGroup G] in
private lemma principal_injective {p₁ : P₁ → B} {p₂ : P₂ → B}
    (hp₁ : IsPrincipalBundle G p₁) (hp₂ : IsPrincipalBundle G p₂)
    {f : P₁ → P₂}
    (hf_proj : ∀ x : P₁, p₂ (f x) = p₁ x)
    (hf_eqv : ∀ (g : G) (x : P₁), f (g • x) = g • f x) :
    Function.Injective f := by
  rcases hp₁ with ⟨_, hp₁_inv, hp₁_triv⟩
  rcases hp₂ with ⟨_, hp₂_inv, hp₂_triv⟩
  intro x₁ x₂ hfx
  have hp_eq : p₁ x₁ = p₁ x₂ := by
    rw [← hf_proj x₁, ← hf_proj x₂, hfx]
  obtain ⟨U₁, _, hbU₁, φ₁, hφ₁_proj, hφ₁_eqv⟩ := hp₁_triv (p₁ x₁)
  obtain ⟨U₂, _, hbU₂, φ₂, _, hφ₂_eqv⟩ := hp₂_triv (p₁ x₁)
  have hx₁U₁ : x₁ ∈ p₁ ⁻¹' U₁ := hbU₁
  have hx₂U₁ : x₂ ∈ p₁ ⁻¹' U₁ := by
    show p₁ x₂ ∈ U₁
    rw [← hp_eq]
    exact hbU₁
  let u : U₁ := ⟨p₁ x₁, hbU₁⟩
  let g₁ : G := (φ₁ ⟨x₁, hx₁U₁⟩).2
  let g₂ : G := (φ₁ ⟨x₂, hx₂U₁⟩).2
  let x₀ : P₁ := (φ₁.symm (u, 1)).1
  have hx₁_eq : x₁ = g₁ • x₀ := by
    have h1 : φ₁ ⟨x₁, hx₁U₁⟩ = (u, g₁) := by
      apply Prod.ext
      · exact Subtype.ext (hφ₁_proj ⟨x₁, hx₁U₁⟩)
      · rfl
    have h2 : (⟨x₁, hx₁U₁⟩ : p₁ ⁻¹' U₁) = φ₁.symm (u, g₁) :=
      φ₁.injective (by rw [h1, φ₁.apply_symm_apply])
    exact (congrArg Subtype.val h2).trans (smul_eq_phi_symm hp₁_inv φ₁ hφ₁_eqv u g₁).symm
  have hx₂_eq : x₂ = g₂ • x₀ := by
    have h1 : φ₁ ⟨x₂, hx₂U₁⟩ = (u, g₂) := by
      apply Prod.ext
      · exact Subtype.ext ((hφ₁_proj ⟨x₂, hx₂U₁⟩).trans hp_eq.symm)
      · rfl
    have h2 : (⟨x₂, hx₂U₁⟩ : p₁ ⁻¹' U₁) = φ₁.symm (u, g₂) :=
      φ₁.injective (by rw [h1, φ₁.apply_symm_apply])
    exact (congrArg Subtype.val h2).trans (smul_eq_phi_symm hp₁_inv φ₁ hφ₁_eqv u g₂).symm
  have hfx₀U₂ : f x₀ ∈ p₂ ⁻¹' U₂ := by
    show p₂ (f x₀) ∈ U₂
    rw [hf_proj, phi_symm_proj φ₁ hφ₁_proj]
    exact hbU₂
  have hfx₁U₂ : g₁ • f x₀ ∈ p₂ ⁻¹' U₂ := by
    show p₂ (g₁ • f x₀) ∈ U₂
    rw [hp₂_inv]
    exact hfx₀U₂
  have hfx₂U₂ : g₂ • f x₀ ∈ p₂ ⁻¹' U₂ := by
    show p₂ (g₂ • f x₀) ∈ U₂
    rw [hp₂_inv]
    exact hfx₀U₂
  have hsub_eq : (⟨g₁ • f x₀, hfx₁U₂⟩ : p₂ ⁻¹' U₂) = ⟨g₂ • f x₀, hfx₂U₂⟩ := by
    apply Subtype.ext
    show g₁ • f x₀ = g₂ • f x₀
    rw [← hf_eqv, ← hf_eqv, ← hx₁_eq, ← hx₂_eq, hfx]
  have hφ₂_eq := congrArg (fun z => (φ₂ z).2) hsub_eq
  rw [hφ₂_eqv g₁ ⟨f x₀, hfx₀U₂⟩ hfx₁U₂, hφ₂_eqv g₂ ⟨f x₀, hfx₀U₂⟩ hfx₂U₂] at hφ₂_eq
  have hg_eq : g₁ = g₂ := mul_right_cancel hφ₂_eq
  rw [hx₁_eq, hx₂_eq, hg_eq]

end PrincipalBundleIso

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_17179.main := by
  intro G P₁ P₂ B _ _ _ _ _ _ _ _ p₁ p₂ hp₁ hp₂ f hf_cont hf_proj hf_eqv
  have hinj : Function.Injective f := principal_injective hp₁ hp₂ hf_proj hf_eqv
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨U, _, hyU, s, _, hfs⟩ := local_inverse hp₁ hp₂ hf_cont hf_proj hf_eqv (p₂ y)
    exact ⟨s ⟨y, hyU⟩, hfs ⟨y, hyU⟩⟩
  let e : P₁ ≃ P₂ := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hsymm_cont : Continuous e.symm := by
    rw [continuous_iff_continuousAt]
    intro y
    obtain ⟨U, hU_open, hyU, s, hs_cont, hfs⟩ :=
      local_inverse hp₁ hp₂ hf_cont hf_proj hf_eqv (p₂ y)
    have hV_open : IsOpen (p₂ ⁻¹' U) := hU_open.preimage hp₂.1
    have hcont_on : ContinuousOn e.symm (p₂ ⁻¹' U) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : (p₂ ⁻¹' U).domRestrict e.symm = s := by
        funext z
        apply hinj
        show e (e.symm z.1) = f (s z)
        rw [e.apply_symm_apply, hfs z]
      rw [hEq]
      exact hs_cont
    exact hcont_on.continuousAt (hV_open.mem_nhds hyU)
  exact ⟨⟨e, hf_cont, hsymm_cont⟩, fun _ => rfl⟩

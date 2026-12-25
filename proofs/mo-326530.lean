import OMAStatements.S_mo_326530
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_326530.main := by
  intro A F B _ _ _ ψ φ δ i h1 h2 h3
  have hker : (ψ - AddMonoidHom.id A).range ≤ δ.ker := by
    rintro a ⟨x, rfl⟩
    exact (h1 _).mpr ⟨x, rfl⟩
  let δbar : A ⧸ (ψ - AddMonoidHom.id A).range →+ F :=
    QuotientAddGroup.lift (ψ - AddMonoidHom.id A).range δ hker
  let s : {b : B // φ b = b} → F := fun b => ((h3 b.1).mp b.2).choose
  have hs : ∀ b : {b : B // φ b = b}, i (s b) = b.1 := fun b => ((h3 b.1).mp b.2).choose_spec
  let fwd : (A ⧸ (ψ - AddMonoidHom.id A).range) × {b : B // φ b = b} → F :=
    fun p => δbar p.1 + s p.2
  have hiδ : ∀ a : A, i (δ a) = 0 := fun a => (h2 (δ a)).mpr ⟨a, rfl⟩
  refine ⟨Equiv.ofBijective fwd ⟨?_, ?_⟩⟩
  · rintro ⟨q₁, b₁⟩ ⟨q₂, b₂⟩ h
    obtain ⟨a₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
    obtain ⟨a₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
    change δ a₁ + s b₁ = δ a₂ + s b₂ at h
    have hb : b₁ = b₂ := by
      apply Subtype.ext
      have := congrArg i h
      simp only [map_add, hiδ, zero_add, hs] at this
      exact this
    subst hb
    have hδ : δ (a₁ - a₂) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (add_right_cancel h)
    obtain ⟨x, hx⟩ := (h1 (a₁ - a₂)).mp hδ
    have hq : (a₁ : A ⧸ (ψ - AddMonoidHom.id A).range) = a₂ := by
      rw [QuotientAddGroup.eq]
      refine ⟨-x, ?_⟩
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.id_apply, map_neg]
      rw [show -a₁ + a₂ = -(a₁ - a₂) by abel, ← hx]
    exact Prod.ext hq rfl
  · intro f
    have hfb : φ (i f) = i f := (h3 (i f)).mpr ⟨f, rfl⟩
    let b : {b : B // φ b = b} := ⟨i f, hfb⟩
    have hdiff : i (f - s b) = 0 := by rw [map_sub, hs, sub_self]
    obtain ⟨a, ha⟩ := (h2 (f - s b)).mp hdiff
    refine ⟨(QuotientAddGroup.mk a, b), ?_⟩
    change δ a + s b = f
    rw [ha, sub_add_cancel]

import OMAStatements.S_mo_84173
import Mathlib.Tactic.Ring

open OMA.S_mo_84173

private lemma deriv_zero {A : Type} [CommRing A] (D : RingDeriv A) :
    D.toFun 0 = 0 := by
  have := D.map_add 0 0
  rw [add_zero] at this
  have hsub := congrArg (fun z => z - D.toFun 0) this
  simpa using hsub.symm

private lemma deriv_neg {A : Type} [CommRing A] (D : RingDeriv A) (x : A) :
    D.toFun (-x) = -D.toFun x := by
  have h := D.map_add x (-x)
  rw [add_neg_cancel, deriv_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma deriv_sub {A : Type} [CommRing A] (D : RingDeriv A) (x y : A) :
    D.toFun (x - y) = D.toFun x - D.toFun y := by
  rw [sub_eq_add_neg, D.map_add, deriv_neg, ← sub_eq_add_neg]

theorem OMA.solution : type_of% @OMA.S_mo_84173.main := by
  intro A _ X₁ X₂ P₁ P₂ hP1X1 hP1X2 hP2X1 hP2X2 hP1P2
  have hjac : ∀ f g h : A,
      nhBracket X₁ X₂ P₁ P₂ (nhBracket X₁ X₂ P₁ P₂ f g) h +
      nhBracket X₁ X₂ P₁ P₂ (nhBracket X₁ X₂ P₁ P₂ g h) f +
      nhBracket X₁ X₂ P₁ P₂ (nhBracket X₁ X₂ P₁ P₂ h f) g =
        (X₂.toFun (X₁.toFun f) - X₁.toFun (X₂.toFun f)) *
          (P₁.toFun g * P₂.toFun h - P₂.toFun g * P₁.toFun h) +
        (X₂.toFun (X₁.toFun g) - X₁.toFun (X₂.toFun g)) *
          (P₁.toFun h * P₂.toFun f - P₂.toFun h * P₁.toFun f) +
        (X₂.toFun (X₁.toFun h) - X₁.toFun (X₂.toFun h)) *
          (P₁.toFun f * P₂.toFun g - P₂.toFun f * P₁.toFun g) := by
    intro f g h
    simp only [nhBracket, X₁.map_add, X₂.map_add, P₁.map_add, P₂.map_add,
      deriv_sub, X₁.map_mul, X₂.map_mul, P₁.map_mul, P₂.map_mul,
      hP1X1, hP1X2, hP2X1, hP2X2, hP1P2]
    ring
  refine ⟨?_, ?_, hjac, ?_⟩
  · intro f g
    simp only [nhBracket]
    ring
  · intro f g h
    simp only [nhBracket, X₁.map_mul, X₂.map_mul, P₁.map_mul, P₂.map_mul]
    ring
  · intro p₁ p₂ hp11 hp12 hp21 hp22 hx11 hx12 hx21 hx22
    constructor
    · intro hj f
      have h := hj f p₁ p₂
      rw [hjac f p₁ p₂, hp11, hp12, hp21, hp22, hx11, hx12, hx21, hx22] at h
      have h0 : X₂.toFun (X₁.toFun f) - X₁.toFun (X₂.toFun f) = 0 := by
        simpa [deriv_zero] using h
      exact (sub_eq_zero.mp h0).symm
    · intro hcomm f g h
      rw [hjac f g h, hcomm f, hcomm g, hcomm h]
      ring

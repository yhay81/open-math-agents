import OMAStatements.S_mo_90256
import Mathlib

open OMA.S_mo_90256

theorem OMA.solution : type_of% @OMA.S_mo_90256.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Obj Hom comp hassoc SqZero X Y Z f g hf hg A B i hi v u hcomm
    dsimp only at hcomm
    have hcomm_g : comp i u = comp (comp v f) g := by
      rw [hassoc v f g, hcomm]
    rcases hg i hi (comp v f) u hcomm_g with ⟨m, hm1, hm2⟩
    dsimp only at hm1 hm2
    rcases hf i hi v m hm1 with ⟨w, hw1, hw2⟩
    dsimp only at hw1 hw2
    refine ⟨w, hw1, ?_⟩
    change comp w (comp f g) = u
    rw [← hassoc, hw2, hm2]
  · intro Obj Hom comp hassoc SqZero P X Y Y' p₁ p₂ f q hsq hpull hf A B i hi v u hcomm
    dsimp only at hcomm
    have hcomm_f : comp i (comp u q) = comp (comp v p₁) f := by
      calc
        comp i (comp u q) = comp (comp i u) q := (hassoc i u q).symm
        _ = comp (comp v p₂) q := by rw [hcomm]
        _ = comp v (comp p₂ q) := hassoc v p₂ q
        _ = comp v (comp p₁ f) := by rw [hsq]
        _ = comp (comp v p₁) f := (hassoc v p₁ f).symm
    rcases hf i hi (comp v p₁) (comp u q) hcomm_f with ⟨a, ha1, ha2⟩
    dsimp only at ha1 ha2
    rcases hpull a u ha2 with ⟨w, ⟨hw1, hw2⟩, _⟩
    refine ⟨w, ?_, hw2⟩
    have hcomp_eq : comp (comp i w) p₁ = comp v p₁ ∧ comp (comp i w) p₂ = comp v p₂ := by
      constructor
      · rw [hassoc, hw1, ha1]
      · rw [hassoc, hw2, hcomm]
    have hvv : comp v p₁ = comp v p₁ ∧ comp v p₂ = comp v p₂ := ⟨rfl, rfl⟩
    have hvp : comp (comp v p₁) f = comp (comp v p₂) q := by
      rw [hassoc, hsq, ← hassoc]
    rcases hpull (comp v p₁) (comp v p₂) hvp with ⟨v0, hv0, huniq⟩
    have h1 : comp i w = v0 := huniq (comp i w) hcomp_eq
    have h2 : v = v0 := huniq v hvv
    exact h1.trans h2.symm
  · intro k _ V W _ _ _ _ df hsurj
    refine ⟨df.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj), ?_⟩
    intro w v hv v'
    constructor
    · intro hv'
      change df (v' - v) = 0
      rw [map_sub, hv', hv, sub_self]
    · intro hmem
      have h0 : df (v' - v) = 0 := hmem
      rw [map_sub, hv] at h0
      exact sub_eq_zero.mp h0
  · intro R _ A B _ _ _ _ π hsurj ι φ
    choose a ha using fun i : ι => hsurj (φ (MvPolynomial.X i))
    refine ⟨MvPolynomial.aeval a, ?_⟩
    ext i
    simp [ha i]

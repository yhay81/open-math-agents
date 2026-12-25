import OMAStatements.S_mo_309367
import Mathlib

open OMA.S_mo_309367

theorem OMA.solution : type_of% @OMA.S_mo_309367.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k V η Ω₃ p₁ p₂ hnd h1 h2
    funext a b
    exact hnd _ _ fun c => (h1 a b c).trans (h2 a b c).symm
  · intro k V η Ω₃ p e hsym hnd h12 h23 hp hunit
    have hcomm : ∀ a b, p a b = p b a := fun a b =>
      hnd _ _ fun c => by rw [hp, h12, hp]
    have hfrob : ∀ a b c, η (p a b) c = η a (p b c) := fun a b c => by
      calc η (p a b) c = Ω₃ a b c := hp a b c
        _ = Ω₃ b a c := h12 a b c
        _ = Ω₃ b c a := h23 b a c
        _ = Ω₃ c b a := h12 b c a
        _ = η (p c b) a := (hp c b a).symm
        _ = η a (p c b) := hsym _ _
        _ = η a (p b c) := by rw [hcomm c b]
    have heL : ∀ a, p e a = a := fun a =>
      hnd _ _ fun c => by rw [hp, hunit]
    refine ⟨hcomm, hfrob, fun a => ⟨heL a, by rw [hcomm, heL]⟩, fun hsplit a b c => ?_⟩
    apply hnd; intro d
    calc η (p (p a b) c) d
        = η (p a b) (p c d) := hfrob _ _ _
      _ = η (p b c) (p a d) := hsplit a b c d
      _ = η (p (p b c) a) d := (hfrob _ _ _).symm
      _ = η (p a (p b c)) d := by rw [hcomm (p b c) a]
  · intro g₁ n₁ g₂ n₂ g n
    simp only [stabDeg]
    exact ⟨by push_cast; ring, fun h1 h2 => by omega, by push_cast; ring⟩

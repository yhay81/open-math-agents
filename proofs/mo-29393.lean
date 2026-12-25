import OMAStatements.S_mo_29393
import Mathlib

open OMA.S_mo_29393

theorem OMA.solution : type_of% @OMA.S_mo_29393.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k A _ _ _ τ a b c
    dsimp only
    exact ⟨by rw [mul_comm], by rw [mul_assoc], by rw [mul_comm a b],
      by rw [show a * b * c = a * c * b by ring],
      by rw [show a * b * c = c * b * a by ring]⟩
  · intro k A _ η μ hsym hnd hcomm hfrob
    constructor
    · intro hassoc a b c d
      calc η (μ a b) (μ c d)
          = η (μ (μ a b) c) d := (hfrob _ _ _).symm
        _ = η (μ a (μ b c)) d := by rw [hassoc]
        _ = η (μ (μ b c) a) d := by rw [hcomm a (μ b c)]
        _ = η (μ b c) (μ a d) := hfrob _ _ _
    · intro hwdvv a b c
      apply hnd; intro d
      calc η (μ (μ a b) c) d
          = η (μ a b) (μ c d) := hfrob _ _ _
        _ = η (μ b c) (μ a d) := hwdvv a b c d
        _ = η (μ (μ b c) a) d := (hfrob _ _ _).symm
        _ = η (μ a (μ b c)) d := by rw [hcomm (μ b c) a]
  · refine ⟨fun x y => by simp [dot2]; ring, ?_, fun x y => ?_, fun x y z => ?_, ?_⟩
    · intro x y h
      funext i
      fin_cases i
      · simpa [dot2] using h ![1, 0]
      · simpa [dot2] using h ![0, 1]
    · funext i; fin_cases i <;> simp [mul2] <;> ring
    · simp [dot2, mul2]; ring
    · refine ⟨![1, 0], ![1, 0], ![0, 1], fun h => ?_⟩
      have h1 := congrFun h 1
      norm_num [mul2] at h1
  · intro k A B _ _ _ _ _ e τ lam hlam hnd
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have h0 : e.symm a = 0 := hnd (e.symm a) fun b => by
        have := ha (e b)
        simpa [map_mul] using this
      calc a = e (e.symm a) := (e.apply_symm_apply a).symm
        _ = e 0 := by rw [h0]
        _ = 0 := map_zero e
    · exact hnd a fun b => (mul_eq_zero.mp (ha b)).resolve_left hlam

import OMAStatements.S_mo_401026
import Mathlib.Data.ZMod.Basic

open OMA.S_mo_401026

theorem OMA.solution : type_of% @OMA.S_mo_401026.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M N _ _ i hi y
    induction y using Quotient.ind with
    | _ q =>
      rcases hi q.1 with ⟨a, ha⟩
      rcases hi q.2 with ⟨b, hb⟩
      refine ⟨Quotient.mk (grothSetoid M) (a, b), ?_⟩
      change Quotient.mk (grothSetoid N) (i a, i b) = Quotient.mk (grothSetoid N) q
      rw [ha, hb]
  · intro M _ x y
    refine ⟨?_, ?_⟩
    · constructor
      · intro h
        rcases Quotient.exact h with ⟨c, hc⟩
        exact ⟨c, by simpa using hc⟩
      · rintro ⟨z, hz⟩
        exact Quotient.sound ⟨z, by simpa using hz⟩
    · intro hsq
      rw [mul_pow, inv_pow, ← map_pow, ← map_pow, hsq, mul_inv_cancel]
  · refine ⟨ZMod 4, inferInstance, (0 : ZMod 4), (2 : ZMod 4), ?_, ?_, ?_⟩
    · decide
    · decide
    · rw [mul_inv_eq_one]
      exact Quotient.sound ⟨(0 : ZMod 4), by decide⟩
  · intro M G _ _ P
    let Q : Groth M →* G :=
      { toFun := Quotient.lift (fun p => P p.1 * (P p.2)⁻¹) (fun p q ⟨c, hc⟩ => by
          have h := congrArg P hc
          simp only [map_mul] at h
          have h' : P p.1 * P q.2 = P q.1 * P p.2 := mul_right_cancel h
          rw [mul_inv_eq_iff_eq_mul]
          calc P p.1 = P p.1 * P q.2 * (P q.2)⁻¹ := by simp
            _ = P q.1 * P p.2 * (P q.2)⁻¹ := by rw [h']
            _ = P q.1 * (P q.2)⁻¹ * P p.2 := by simp only [mul_assoc, mul_left_comm, mul_comm])
        map_one' := by
          change P 1 * (P 1)⁻¹ = 1
          simp
        map_mul' := fun a b => by
          induction a using Quotient.ind with
          | _ p =>
            induction b using Quotient.ind with
            | _ q =>
              change P (p.1 * q.1) * (P (p.2 * q.2))⁻¹ =
                (P p.1 * (P p.2)⁻¹) * (P q.1 * (P q.2)⁻¹)
              simp only [map_mul, mul_inv, mul_assoc, mul_left_comm] }
    refine ⟨Q, ?_, ?_⟩
    · ext x
      change P x * (P 1)⁻¹ = P x
      simp
    · intro Q' hQ'
      ext a
      induction a using Quotient.ind with
      | _ p =>
        have hdecomp : Quotient.mk (grothSetoid M) p = of M p.1 * (of M p.2)⁻¹ :=
          Quotient.sound ⟨1, by simp⟩
        rw [hdecomp, map_mul, map_inv, map_mul, map_inv]
        have h1 : Q' (of M p.1) = P p.1 := by
          simpa using congrArg (fun f : M →* G => f p.1) hQ'
        have h2 : Q' (of M p.2) = P p.2 := by
          simpa using congrArg (fun f : M →* G => f p.2) hQ'
        have h1' : Q (of M p.1) = P p.1 := by
          change P p.1 * (P 1)⁻¹ = P p.1
          simp
        have h2' : Q (of M p.2) = P p.2 := by
          change P p.2 * (P 1)⁻¹ = P p.2
          simp
        rw [h1, h2, h1', h2']

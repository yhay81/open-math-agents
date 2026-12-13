import OMAStatements.S_mo_507723
import Mathlib

open OMA.S_mo_507723 Matrix

private lemma crt1 {m n : ℕ} (h : m.Coprime n) (x : ZMod (m * n)) :
    (ZMod.chineseRemainder h x).1 = ZMod.castHom (dvd_mul_right m n) (ZMod m) x := by
  show (ZMod.cast x : ZMod m × ZMod n).1 = _
  rw [Prod.fst_zmod_cast, ZMod.castHom_apply]

private lemma crt2 {m n : ℕ} (h : m.Coprime n) (x : ZMod (m * n)) :
    (ZMod.chineseRemainder h x).2 = ZMod.castHom (dvd_mul_left n m) (ZMod n) x := by
  show (ZMod.cast x : ZMod m × ZMod n).2 = _
  rw [Prod.snd_zmod_cast, ZMod.castHom_apply]

private lemma red_inj {m n k : ℕ} (h : m.Coprime n)
    {X Y : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod (m * n))}
    (h1 : redL m n k X = redL m n k Y) (h2 : redR m n k X = redR m n k Y) : X = Y := by
  ext i j
  apply (ZMod.chineseRemainder h).injective
  have a := congrFun (congrFun h1 i) j
  have b := congrFun (congrFun h2 i) j
  simp only [redL, redR, Matrix.map_apply] at a b
  exact Prod.ext (by rw [crt1, crt1, a]) (by rw [crt2, crt2, b])

private lemma redL_mul {m n k : ℕ} (A B : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod (m * n))) :
    redL m n k (A * B) = redL m n k A * redL m n k B := by
  simp only [redL, Matrix.map_mul]

private lemma redR_mul {m n k : ℕ} (A B : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod (m * n))) :
    redR m n k (A * B) = redR m n k A * redR m n k B := by
  simp only [redR, Matrix.map_mul]

private lemma redL_J {m n k : ℕ} : redL m n k (J (Fin k) (ZMod (m * n))) = J (Fin k) (ZMod m) := by
  simp only [redL, map_J]

private lemma redR_J {m n k : ℕ} : redR m n k (J (Fin k) (ZMod (m * n))) = J (Fin k) (ZMod n) := by
  simp only [redR, map_J]

private lemma redL_T {m n k : ℕ} (A : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod (m * n))) :
    redL m n k Aᵀ = (redL m n k A)ᵀ := by
  simp only [redL, Matrix.transpose_map]

private lemma redR_T {m n k : ℕ} (A : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod (m * n))) :
    redR m n k Aᵀ = (redR m n k A)ᵀ := by
  simp only [redR, Matrix.transpose_map]

theorem OMA.solution : type_of% @OMA.S_mo_507723.main := by
  intro m n k h
  refine ⟨fun A B => ⟨redL_mul A B, redR_mul A B⟩, fun A hA => ⟨?_, ?_⟩, fun B hB C hC => ?_⟩
  · rw [SymplecticGroup.mem_iff] at hA ⊢
    rw [← redL_T, ← redL_J, ← redL_mul, ← redL_mul, hA]
  · rw [SymplecticGroup.mem_iff] at hA ⊢
    rw [← redR_T, ← redR_J, ← redR_mul, ← redR_mul, hA]
  · let e := ZMod.chineseRemainder h
    let A : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod (m * n)) :=
      Matrix.of fun i j => e.symm (B i j, C i j)
    have hL : redL m n k A = B := by
      ext i j
      simp only [redL, Matrix.map_apply, A, Matrix.of_apply]
      rw [← crt1 h, RingEquiv.apply_symm_apply]
    have hR : redR m n k A = C := by
      ext i j
      simp only [redR, Matrix.map_apply, A, Matrix.of_apply]
      rw [← crt2 h, RingEquiv.apply_symm_apply]
    refine ⟨A, ⟨?_, hL, hR⟩, fun A' ⟨_, h1, h2⟩ => red_inj h (h1.trans hL.symm) (h2.trans hR.symm)⟩
    rw [SymplecticGroup.mem_iff] at hB hC ⊢
    apply red_inj h
    · rw [redL_mul, redL_mul, redL_T, redL_J, hL, hB]
    · rw [redR_mul, redR_mul, redR_T, redR_J, hR, hC]

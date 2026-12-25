import OMAStatements.S_mo_38525
import Mathlib

open OMA.S_mo_38525

theorem OMA.solution : type_of% @OMA.S_mo_38525.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro K _ A _ _ B ⟨hsym, hinv, _⟩
    have hcyc : ∀ a b c : A, B (a * b) c = B (b * c) a ∧ B (a * b) c = B (c * a) b := by
      intro a b c
      refine ⟨(hinv a b c).trans (hsym a (b * c)), ?_⟩
      calc B (a * b) c = B c (a * b) := hsym _ _
        _ = B (c * a) b := (hinv c a b).symm
    have hrec : ∀ a b : A, B a b = B (a * b) 1 := fun a b => by
      rw [hinv a b 1, mul_one]
    let C : Submodule K A := Submodule.span K {x : A | ∃ a b : A, x = a * b - b * a}
    let tr : A →ₗ[K] K := B.flip 1
    let τ : (A ⧸ C) →ₗ[K] K := C.liftQ tr (by
      rw [Submodule.span_le]
      rintro _ ⟨a, b, rfl⟩
      change B (a * b - b * a) 1 = 0
      rw [map_sub, LinearMap.sub_apply, hinv a b 1, mul_one, hinv b a 1, mul_one,
        hsym b a, sub_self])
    exact ⟨hcyc, hrec, τ, fun _ => rfl⟩
  · intro K _ n
    let B : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K →ₗ[K] K :=
      { toFun := fun M =>
          { toFun := fun N => Matrix.trace (M * N)
            map_add' := fun N₁ N₂ => by rw [mul_add, Matrix.trace_add]
            map_smul' := fun r N => by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl }
        map_add' := fun M₁ M₂ => by
          apply LinearMap.ext; intro N
          change Matrix.trace ((M₁ + M₂) * N) = Matrix.trace (M₁ * N) + Matrix.trace (M₂ * N)
          rw [add_mul, Matrix.trace_add]
        map_smul' := fun r M => by
          apply LinearMap.ext; intro N
          change Matrix.trace ((r • M) * N) = r • Matrix.trace (M * N)
          rw [Matrix.smul_mul, Matrix.trace_smul] }
    refine ⟨B, ⟨fun M N => Matrix.trace_mul_comm M N,
      fun M N P => by change Matrix.trace (M * N * P) = Matrix.trace (M * (N * P)); rw [mul_assoc],
      fun M hM => ?_⟩, fun _ _ => rfl⟩
    ext i j
    have hij := hM (Matrix.single j i (1 : K))
    change Matrix.trace (M * Matrix.single j i (1 : K)) = 0 at hij
    have hval : Matrix.trace (M * Matrix.single j i (1 : K)) = M i j := by
      dsimp [Matrix.trace, Matrix.diag]
      rw [Finset.sum_eq_single i]
      · rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro k _ hk
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero; intro l _
        simp [hk.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rwa [hval] at hij
  · intro K _
    let B : TrivSqZeroExt K K →ₗ[K] TrivSqZeroExt K K →ₗ[K] K :=
      { toFun := fun p =>
          { toFun := fun q => p.fst * q.snd + p.snd * q.fst
            map_add' := fun q₁ q₂ => by simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]; ring
            map_smul' := fun r q => by
              simp only [TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul, smul_eq_mul,
                RingHom.id_apply]; ring }
        map_add' := fun p₁ p₂ => by
          apply LinearMap.ext; intro q
          change (p₁.fst + p₂.fst) * q.snd + (p₁.snd + p₂.snd) * q.fst =
            (p₁.fst * q.snd + p₁.snd * q.fst) + (p₂.fst * q.snd + p₂.snd * q.fst)
          ring
        map_smul' := fun r p => by
          apply LinearMap.ext; intro q
          change (r * p.fst) * q.snd + (r * p.snd) * q.fst = r * (p.fst * q.snd + p.snd * q.fst)
          ring }
    let B₀ : TrivSqZeroExt K K →ₗ[K] TrivSqZeroExt K K →ₗ[K] K :=
      { toFun := fun p =>
          { toFun := fun q => p.fst * q.fst
            map_add' := fun q₁ q₂ => by simp only [TrivSqZeroExt.fst_add]; ring
            map_smul' := fun r q => by
              simp only [TrivSqZeroExt.fst_smul, smul_eq_mul, RingHom.id_apply]; ring }
        map_add' := fun p₁ p₂ => by
          apply LinearMap.ext; intro q
          change (p₁.fst + p₂.fst) * q.fst = p₁.fst * q.fst + p₂.fst * q.fst
          ring
        map_smul' := fun r p => by
          apply LinearMap.ext; intro q
          change (r * p.fst) * q.fst = r * (p.fst * q.fst)
          ring }
    refine ⟨B, B₀, ⟨?_, ?_, ?_⟩, fun _ _ => rfl, fun _ _ => rfl,
      fun p q => mul_comm p.fst q.fst,
      fun p q r => by
        change (p.fst * q.fst) * r.fst = p.fst * (q.fst * r.fst)
        exact mul_assoc _ _ _,
      ?_⟩
    · intro p q; change p.fst * q.snd + p.snd * q.fst = q.fst * p.snd + q.snd * p.fst; ring
    · intro p q r
      simp only [B, LinearMap.coe_mk, AddHom.coe_mk, TrivSqZeroExt.fst_mul,
        TrivSqZeroExt.snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      ring
    · intro p hp
      have h1 : p.fst * (1 : K) + p.snd * 0 = 0 := hp (TrivSqZeroExt.inr 1)
      have h2 : p.fst * 0 + p.snd * (1 : K) = 0 := hp (TrivSqZeroExt.inl 1)
      apply TrivSqZeroExt.ext
      · simpa using h1
      · simpa using h2
    · intro hdeg
      have hz : TrivSqZeroExt.inr (1 : K) = 0 := hdeg.2.2 (TrivSqZeroExt.inr 1) (fun q => by
        change (0 : K) * q.fst = 0
        exact zero_mul _)
      have : (1 : K) = 0 := congrArg TrivSqZeroExt.snd hz
      exact one_ne_zero this

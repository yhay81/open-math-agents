import OMAStatements.S_mo_235592
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open TensorProduct OMA.S_mo_235592

namespace OMA_Helpers_mo_235592

private lemma zsmul_mk {A : Type} [AddCommGroup A] (r : ℤ) (a : A) (s : nonZeroDivisors ℤ) :
    LocalizedModule.mk (r • a) s = r • LocalizedModule.mk a s :=
  (AddMonoidHom.mk' (fun m : A => LocalizedModule.mk m s)
    (fun m₁ m₂ => by
      rw [LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
      exact ⟨1, by
        change (1 : ℤ) • (((s : ℤ) * (s : ℤ)) • (m₁ + m₂)) =
          (1 : ℤ) • ((s : ℤ) • ((s : ℤ) • m₁ + (s : ℤ) • m₂))
        rw [one_smul, one_smul, smul_add, smul_add, ← mul_smul, ← mul_smul]⟩)).map_zsmul r a

private lemma rat_mk_eq {A : Type} [AddCommGroup A] (a : A) (m : ℤ) (n : ℕ) (hn : n ≠ 0) :
    LocalizedModule.mk ((m / (n : ℚ)).num • a)
        ⟨((m / (n : ℚ)).den : ℤ),
          mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast (m / (n : ℚ)).den_nz)⟩ =
      LocalizedModule.mk (m • a)
        ⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn)⟩ := by
  set q : ℚ := m / (n : ℚ)
  rw [LocalizedModule.mk_eq]
  refine ⟨1, ?_⟩
  have hq : (q.num : ℚ) / (q.den : ℚ) = (m : ℚ) / (n : ℚ) := Rat.num_div_den q
  have hqden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hcross_q : (q.num : ℚ) * (n : ℚ) = (m : ℚ) * (q.den : ℚ) := (div_eq_div_iff hqden hnq).1 hq
  have hcross : (n : ℤ) * q.num = (q.den : ℤ) * m := by
    have h1 : ((n : ℤ) * q.num : ℚ) = ((q.den : ℤ) * m : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h1
  change (1 : ℤ) • ((n : ℤ) • (q.num • a)) = (1 : ℤ) • ((q.den : ℤ) • (m • a))
  rw [one_smul, one_smul, ← mul_smul, ← mul_smul, hcross]

private noncomputable def toLocalized (A : Type) [AddCommGroup A] :
    A ⊗[ℤ] ℚ →ₗ[ℤ] LocalizedModule (nonZeroDivisors ℤ) A :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun q =>
            LocalizedModule.mk (q.num • a)
              ⟨(q.den : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast q.den_nz)⟩
          map_add' := fun q₁ q₂ => by
            have hadd : q₁ + q₂ =
                ((q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ) : ℤ) : ℚ) /
                  ((q₁.den * q₂.den : ℕ) : ℚ) := by
              have h1 : q₁ = (q₁.num : ℚ) / (q₁.den : ℚ) := (Rat.num_div_den q₁).symm
              have h2 : q₂ = (q₂.num : ℚ) / (q₂.den : ℚ) := (Rat.num_div_den q₂).symm
              have hd1 : (q₁.den : ℚ) ≠ 0 := by exact_mod_cast q₁.den_nz
              have hd2 : (q₂.den : ℚ) ≠ 0 := by exact_mod_cast q₂.den_nz
              conv_lhs => rw [h1, h2]
              rw [div_add_div _ _ hd1 hd2]
              push_cast
              ring
            have hdnz : q₁.den * q₂.den ≠ 0 := mul_ne_zero q₁.den_nz q₂.den_nz
            conv_lhs => rw [hadd]
            rw [rat_mk_eq a (q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ))
              (q₁.den * q₂.den) hdnz]
            rw [LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
            refine ⟨1, ?_⟩
            change (1 : ℤ) • (((q₁.den : ℤ) * (q₂.den : ℤ)) •
                ((q₁.num * (q₂.den : ℤ) + q₂.num * (q₁.den : ℤ)) • a)) =
              (1 : ℤ) • (((q₁.den * q₂.den : ℕ) : ℤ) •
                ((q₂.den : ℤ) • (q₁.num • a) + (q₁.den : ℤ) • (q₂.num • a)))
            rw [one_smul, one_smul, smul_add, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul,
              mul_add, add_smul]
            push_cast
            have hc1 : (q₁.den : ℤ) * (q₂.den : ℤ) * (q₁.num * (q₂.den : ℤ)) =
                (q₁.den : ℤ) * (q₂.den : ℤ) * (q₂.den : ℤ) * q₁.num := by ring
            have hc2 : (q₁.den : ℤ) * (q₂.den : ℤ) * (q₂.num * (q₁.den : ℤ)) =
                (q₁.den : ℤ) * (q₂.den : ℤ) * (q₁.den : ℤ) * q₂.num := by ring
            rw [hc1, hc2, ← mul_smul]
          map_smul' := fun r q => by
            have hsmul : r • q = ((r * q.num : ℤ) : ℚ) / (q.den : ℚ) := by
              have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
              rw [zsmul_eq_mul]
              conv_lhs => rw [hq]
              push_cast
              ring
            dsimp only [RingHom.id_apply]
            conv_lhs => rw [hsmul]
            rw [rat_mk_eq a (r * q.num) q.den q.den_nz, mul_smul]
            exact zsmul_mk r (q.num • a) _ }
      map_add' := fun a₁ a₂ => by
        ext q
        change LocalizedModule.mk (q.num • (a₁ + a₂)) _ =
          LocalizedModule.mk (q.num • a₁) _ + LocalizedModule.mk (q.num • a₂) _
        rw [LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        change (1 : ℤ) • (((q.den : ℤ) * (q.den : ℤ)) • (q.num • (a₁ + a₂))) =
          (1 : ℤ) • ((q.den : ℤ) • ((q.den : ℤ) • (q.num • a₁) + (q.den : ℤ) • (q.num • a₂)))
        rw [one_smul, one_smul, smul_add, smul_add, smul_add,
          ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul]
      map_smul' := fun r a => by
        ext q
        dsimp only [RingHom.id_apply]
        change LocalizedModule.mk (q.num • (r • a)) _ = r • LocalizedModule.mk (q.num • a) _
        rw [smul_comm]
        exact zsmul_mk r (q.num • a) _ }

end OMA_Helpers_mo_235592

theorem OMA.solution : type_of% @OMA.S_mo_235592.main := by
  refine ⟨?_, ?_⟩
  · intro A _ x
    constructor
    · intro h0
      have hloc := congrArg (OMA_Helpers_mo_235592.toLocalized A) h0
      rw [map_zero] at hloc
      change LocalizedModule.mk ((1 : ℚ).num • x)
        ⟨((1 : ℚ).den : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast (1 : ℚ).den_nz)⟩ =
        0 at hloc
      have h1_sub : (⟨((1 : ℚ).den : ℤ),
          mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast (1 : ℚ).den_nz)⟩ :
          nonZeroDivisors ℤ) = 1 := Subtype.ext rfl
      have h1_num : (1 : ℚ).num • x = x := one_smul ℤ x
      rw [h1_sub, h1_num] at hloc
      have hmk0 : LocalizedModule.mk x (1 : nonZeroDivisors ℤ) =
          LocalizedModule.mk (0 : A) (1 : nonZeroDivisors ℤ) := by
        simpa using hloc
      rw [LocalizedModule.mk_eq] at hmk0
      rcases hmk0 with ⟨⟨s, hs⟩, hse⟩
      have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
      have hsx : s • x = 0 := by
        simpa using hse
      refine ⟨s.natAbs, Int.natAbs_pos.2 hs0, ?_⟩
      rcases Int.natAbs_eq s with hpos | hneg
      · have : (s.natAbs : ℤ) • x = 0 := by rwa [← hpos]
        simpa [natCast_zsmul] using this
      · have : (s.natAbs : ℤ) • x = 0 := by
          have h1 : (-(s.natAbs : ℤ)) • x = 0 := by rwa [← hneg]
          rw [neg_smul, neg_eq_zero] at h1
          exact h1
        simpa [natCast_zsmul] using this
    · rintro ⟨k, hk, hkx⟩
      have hk_ne : (k : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
      have h1 : (1 : ℚ) = (k : ℤ) • ((k : ℚ)⁻¹) := by
        rw [zsmul_eq_mul]
        push_cast
        exact (mul_inv_cancel₀ hk_ne).symm
      rw [h1, ← TensorProduct.smul_tmul, natCast_zsmul, hkx, TensorProduct.zero_tmul]
  · intro K G V _ _ _ _ k hk ρ
    constructor
    · intro h g
      ext v
      have hg := congrArg (fun e : (Fin k → V) ≃ₗ[K] (Fin k → V) => e (fun _ => v) ⟨0, hk⟩) (h g)
      exact hg
    · intro h g
      ext v i
      change ρ g (v i) = v i
      rw [h g]
      rfl

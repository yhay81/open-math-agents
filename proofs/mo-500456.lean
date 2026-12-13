import OMAStatements.S_mo_500456

open OMA.S_mo_500456

namespace OMA.P_mo_500456

section Bilin

variable {R : Type} [CommRing R] (I : Ideal R)
variable {M N P : Type} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

theorem map_smul_mem_adic (f : N →ₗ[R] P) (n : ℕ) :
    (I ^ n • (⊤ : Submodule R N)) ≤
      LinearMap.ker ((I ^ n • (⊤ : Submodule R P)).mkQ.comp f) := by
  intro x hx
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr y _
    rw [map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · intro y z hy hz
    rw [map_add]
    exact Submodule.add_mem _ hy hz

/-- The induced R-bilinear map on the n-th I-adic quotients. -/
def quotBilin (B : M →ₗ[R] N →ₗ[R] P) (n : ℕ) :
    AdicQuot R I M n →ₗ[R] AdicQuot R I N n →ₗ[R] AdicQuot R I P n :=
  Submodule.liftQ (I ^ n • (⊤ : Submodule R M))
    { toFun := fun m => Submodule.liftQ (I ^ n • (⊤ : Submodule R N))
        ((I ^ n • (⊤ : Submodule R P)).mkQ.comp (B m))
        (map_smul_mem_adic I (B m) n)
      map_add' := fun m₁ m₂ => by
        apply Submodule.linearMap_qext (I ^ n • (⊤ : Submodule R N))
        ext y
        simp [map_add]
      map_smul' := fun r m => by
        apply Submodule.linearMap_qext (I ^ n • (⊤ : Submodule R N))
        ext y
        simp [map_smul] }
    (by
      intro m hm
      rw [LinearMap.mem_ker]
      apply Submodule.linearMap_qext (I ^ n • (⊤ : Submodule R N))
      ext y
      change Submodule.Quotient.mk (B m y) = (0 : AdicQuot R I P n)
      rw [Submodule.Quotient.mk_eq_zero]
      refine Submodule.smul_induction_on hm ?_ ?_
      · intro r hr m' _
        simp only [map_smul, LinearMap.smul_apply]
        exact Submodule.smul_mem_smul hr Submodule.mem_top
      · intro m₁ m₂ h₁ h₂
        simp only [map_add, LinearMap.add_apply]
        exact Submodule.add_mem _ h₁ h₂)

@[simp]
theorem quotBilin_mk (B : M →ₗ[R] N →ₗ[R] P) (n : ℕ) (m : M) (y : N) :
    quotBilin I B n (Submodule.Quotient.mk m) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (B m y) := rfl

theorem adicTransition_quotBilin (B : M →ₗ[R] N →ₗ[R] P) (n : ℕ)
    (x : AdicQuot R I M (n + 1)) (y : AdicQuot R I N (n + 1)) :
    adicTransition I n (quotBilin I B (n + 1) x y) =
      quotBilin I B n (adicTransition I n x) (adicTransition I n y) := by
  refine Quotient.inductionOn' x fun m => ?_
  refine Quotient.inductionOn' y fun v => ?_
  rfl

/-- The induced R-bilinear map on I-adic completions. -/
def completionBilin (B : M →ₗ[R] N →ₗ[R] P) :
    AdicCompletion R I M →ₗ[R] AdicCompletion R I N →ₗ[R] AdicCompletion R I P where
  toFun x :=
    { toFun := fun y =>
        ⟨fun n => quotBilin I B n (x.1 n) (y.1 n),
         fun n => by
           rw [adicTransition_quotBilin, x.2 n, y.2 n]⟩
      map_add' := fun y₁ y₂ => by
        apply Subtype.ext
        funext n
        exact map_add (quotBilin I B n (x.1 n)) (y₁.1 n) (y₂.1 n)
      map_smul' := fun r y => by
        apply Subtype.ext
        funext n
        exact map_smul (quotBilin I B n (x.1 n)) r (y.1 n) }
  map_add' := fun x₁ x₂ => by
    ext y n
    change quotBilin I B n (x₁.1 n + x₂.1 n) (y.1 n) =
      quotBilin I B n (x₁.1 n) (y.1 n) + quotBilin I B n (x₂.1 n) (y.1 n)
    rw [map_add, LinearMap.add_apply]
  map_smul' := fun r x => by
    ext y n
    change quotBilin I B n (r • x.1 n) (y.1 n) =
      r • quotBilin I B n (x.1 n) (y.1 n)
    rw [map_smul, LinearMap.smul_apply]

end Bilin

end OMA.P_mo_500456

open OMA.P_mo_500456 in
theorem OMA.solution : type_of% @OMA.S_mo_500456.main := by
  intro R _ I C
  refine ⟨fun X => toAdicCompletion I (C.id X),
    fun {X Y Z} => completionBilin I (C.comp (X := X) (Y := Y) (Z := Z)),
    ?_, ?_, ?_, fun _ => rfl, ?_⟩
  · intro X Y f
    apply Subtype.ext
    funext n
    change quotBilin I C.comp n (f.1 n) (Submodule.Quotient.mk (C.id X)) = f.1 n
    refine Quotient.inductionOn' (f.1 n) fun m => ?_
    change Submodule.Quotient.mk (C.comp m (C.id X)) = Submodule.Quotient.mk m
    rw [C.comp_id]
  · intro X Y f
    apply Subtype.ext
    funext n
    change quotBilin I C.comp n (Submodule.Quotient.mk (C.id Y)) (f.1 n) = f.1 n
    refine Quotient.inductionOn' (f.1 n) fun m => ?_
    change Submodule.Quotient.mk (C.comp (C.id Y) m) = Submodule.Quotient.mk m
    rw [C.id_comp]
  · intro W X Y Z h g f
    apply Subtype.ext
    funext n
    change quotBilin I C.comp n (quotBilin I C.comp n (h.1 n) (g.1 n)) (f.1 n) =
      quotBilin I C.comp n (h.1 n) (quotBilin I C.comp n (g.1 n) (f.1 n))
    refine Quotient.inductionOn' (h.1 n) fun hm => ?_
    refine Quotient.inductionOn' (g.1 n) fun gm => ?_
    refine Quotient.inductionOn' (f.1 n) fun fm => ?_
    change Submodule.Quotient.mk (C.comp (C.comp hm gm) fm) =
      Submodule.Quotient.mk (C.comp hm (C.comp gm fm))
    rw [C.comp_assoc]
  · intro X Y Z g f
    apply Subtype.ext
    funext n
    rfl

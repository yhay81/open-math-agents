import OMAStatements.S_mo_340238
import Mathlib

open TopologicalSpace Polynomial
open scoped TensorProduct

namespace MO340238

private abbrev L : Type := LaurentPolynomial ℂ
private noncomputable abbrev f : L[X] := X ^ 2 - C (LaurentPolynomial.T 1)
private abbrev D : Type := AdjoinRoot f

private lemma monic_f : f.Monic := by
  unfold f
  exact Polynomial.monic_X_pow_sub_C (LaurentPolynomial.T 1) (by norm_num)

private lemma natDegree_f : f.natDegree = 2 := by
  unfold f
  exact Polynomial.natDegree_X_pow_sub_C

private lemma invT_mul_T : LaurentPolynomial.T (-1 : ℤ) * LaurentPolynomial.T (1 : ℤ) = (1 : L) := by
  rw [← LaurentPolynomial.T_add]
  norm_num

private lemma zariski_cocycle_trivial
    (S : Type) [TopologicalSpace S] [IrreducibleSpace S]
    (G : Type) [Group G] (ι : Type) (U : ι → Opens S) (g : ι → ι → S → G)
    (hcov : ∀ x, ∃ i, x ∈ U i)
    (hlc : ∀ i j, IsLocallyConstant fun x : (U i ⊓ U j : Opens S) => g i j x)
    (hcoc : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → g i j x * g j k x = g i k x) :
    ∃ h : ι → G, ∀ i j x, x ∈ U i → x ∈ U j → g i j x = h i * (h j)⁻¹ := by
  classical
  obtain ⟨x₀⟩ := ‹IrreducibleSpace S›.toNonempty
  obtain ⟨i₀, hx₀⟩ := hcov x₀
  have hconst : ∀ i j x y, x ∈ U i → x ∈ U j → y ∈ U i → y ∈ U j → g i j x = g i j y := by
    intro i j x y hxi hxj hyi hyj
    let W : Opens S := U i ⊓ U j
    let s1 : Set W := {z : W | g i j z.1 = g i j x}
    let s2 : Set W := {z : W | g i j z.1 = g i j y}
    have hs1 : IsOpen s1 := (hlc i j).isOpen_fiber (g i j x)
    have hs2 : IsOpen s2 := (hlc i j).isOpen_fiber (g i j y)
    have ho1 : IsOpen ((Subtype.val : W → S) '' s1) := W.isOpen.isOpenMap_subtype_val _ hs1
    have ho2 : IsOpen ((Subtype.val : W → S) '' s2) := W.isOpen.isOpenMap_subtype_val _ hs2
    have hne1 : (Set.univ ∩ ((Subtype.val : W → S) '' s1)).Nonempty :=
      ⟨x, trivial, ⟨⟨x, hxi, hxj⟩, rfl, rfl⟩⟩
    have hne2 : (Set.univ ∩ ((Subtype.val : W → S) '' s2)).Nonempty :=
      ⟨y, trivial, ⟨⟨y, hyi, hyj⟩, rfl, rfl⟩⟩
    obtain ⟨z, _, hz1, hz2⟩ :=
      (IrreducibleSpace.isIrreducible_univ (X := S)).isPreirreducible _ _ ho1 ho2 hne1 hne2
    rcases hz1 with ⟨⟨z1, _⟩, h1, rfl⟩
    rcases hz2 with ⟨⟨z2, _⟩, h2, hzeq⟩
    change g i j z1 = g i j x at h1
    change g i j z2 = g i j y at h2
    have hz12 : z2 = z1 := hzeq
    rw [hz12] at h2
    exact h1.symm.trans h2
  have hnonempty : ∀ i j x, x ∈ U i → x ∈ U j → ∃ y, y ∈ U i ∧ y ∈ U j ∧ y ∈ U i₀ := by
    intro i j x hxi hxj
    obtain ⟨y, _, hy1, hy2⟩ :=
      (IrreducibleSpace.isIrreducible_univ (X := S)).isPreirreducible
        ((U i ⊓ U j : Opens S) : Set S) (U i₀ : Set S)
        (U i ⊓ U j).isOpen (U i₀).isOpen ⟨x, trivial, hxi, hxj⟩ ⟨x₀, trivial, hx₀⟩
    exact ⟨y, hy1.1, hy1.2, hy2⟩
  let h : ι → G := fun i =>
    if hi : ∃ y, y ∈ U i ∧ y ∈ U i₀ then g i i₀ hi.choose else 1
  refine ⟨h, fun i j x hxi hxj => ?_⟩
  obtain ⟨y, hyi, hyj, hy0⟩ := hnonempty i j x hxi hxj
  have hi_ex : ∃ z, z ∈ U i ∧ z ∈ U i₀ := ⟨y, hyi, hy0⟩
  have hj_ex : ∃ z, z ∈ U j ∧ z ∈ U i₀ := ⟨y, hyj, hy0⟩
  have hhi : h i = g i i₀ y := by
    simp only [h, dif_pos hi_ex]
    exact hconst i i₀ hi_ex.choose y hi_ex.choose_spec.1 hi_ex.choose_spec.2 hyi hy0
  have hhj : h j = g j i₀ y := by
    simp only [h, dif_pos hj_ex]
    exact hconst j i₀ hj_ex.choose y hj_ex.choose_spec.1 hj_ex.choose_spec.2 hyj hy0
  rw [hconst i j x y hxi hxj hyi hyj, hhi, hhj]
  exact eq_mul_inv_of_mul_eq (hcoc i j i₀ y hyi hyj hy0)

private lemma etale_line_double : Algebra.Etale L D := by
  let invT : L := LaurentPolynomial.T (-1)
  have hTT : invT * LaurentPolynomial.T (1 : ℤ) = (1 : L) := invT_mul_T
  have hderiv : derivative f = C (2 : L) * X := by
    unfold f
    rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero]
    simp [map_ofNat]
  have hhalf : (2 : L) * LaurentPolynomial.C (1 / 2 : ℂ) = 1 := by
    change LaurentPolynomial.C (2 : ℂ) * LaurentPolynomial.C (1 / 2 : ℂ) = 1
    rw [← map_mul]; norm_num
  let P : StandardEtalePair L := {
    f := f
    monic_f := monic_f
    g := 1
    cond := ⟨C (invT * LaurentPolynomial.C (1 / 2 : ℂ)) * X, -C invT, 0, by
      rw [hderiv, pow_zero]
      have : C (2 : L) * X * (C (invT * LaurentPolynomial.C (1 / 2 : ℂ)) * X) +
          (X ^ 2 - C (LaurentPolynomial.T 1)) * (-C invT) =
          C ((2 : L) * LaurentPolynomial.C (1 / 2 : ℂ) * invT) * X ^ 2 -
            C invT * X ^ 2 + C (invT * LaurentPolynomial.T 1) := by
        simp only [map_mul]; ring
      rw [this, hhalf, one_mul, hTT, map_one]
      ring⟩
  }
  have hr : P.HasMap (AdjoinRoot.root f) := ⟨by
    change aeval (AdjoinRoot.root f) f = 0
    exact (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self, by simp [P]⟩
  let toD : P.Ring →ₐ[L] D := P.lift (AdjoinRoot.root f) hr
  let toP : D →ₐ[L] P.Ring :=
    AdjoinRoot.liftAlgHom f (Algebra.ofId L P.Ring) P.X (by
      simpa [P, aeval_def] using P.hasMap_X.1)
  let e : P.Ring ≃ₐ[L] D := AlgEquiv.ofAlgHom toD toP
    (by
      apply AdjoinRoot.algHom_ext
      simp [toD, toP, P.lift_X])
    (by
      apply P.hom_ext
      simp [toD, toP, P.lift_X])
  exact Algebra.Etale.of_equiv e

private lemma faithfullyFlat_line_double : Module.FaithfullyFlat L D := by
  let pb : PowerBasis L D := AdjoinRoot.powerBasis' monic_f
  have : Module.Free L D := Module.Free.of_basis pb.basis
  have hd : 0 < pb.dim := by simp [pb, AdjoinRoot.powerBasis'_dim]
  have : Nontrivial D :=
    ⟨⟨pb.basis ⟨0, hd⟩, 0, pb.basis.ne_zero ⟨0, hd⟩⟩⟩
  infer_instance

private lemma root_sq : (AdjoinRoot.root f : D) ^ 2 = algebraMap L D (LaurentPolynomial.T 1) := by
  have h0 : AdjoinRoot.mk f f = 0 := AdjoinRoot.mk_self
  change AdjoinRoot.mk f (X ^ 2 - C (LaurentPolynomial.T 1)) = 0 at h0
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h0
  exact sub_eq_zero.mp h0

private lemma torsor_data :
    ∃ σ : D ≃ₐ[L] D, σ (AdjoinRoot.root f) = -AdjoinRoot.root f ∧
      ∃ Ψ : (D ⊗[L] D) ≃ₐ[L] D × D, ∀ b c, Ψ (b ⊗ₜ c) = (b * c, b * σ c) := by
  let r : D := AdjoinRoot.root f
  have hr2 : r ^ 2 = algebraMap L D (LaurentPolynomial.T 1) := root_sq
  have hneg : aeval (-r) f = 0 := by
    change aeval (-r) (X ^ 2 - C (LaurentPolynomial.T 1)) = 0
    rw [map_sub, map_pow, aeval_X, aeval_C, neg_sq, hr2, sub_self]
  let σHom : D →ₐ[L] D := AdjoinRoot.liftAlgHom f (Algebra.ofId L D) (-r) hneg
  have hσr : σHom r = -r := by
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  have hσσ : σHom.comp σHom = AlgHom.id L D := by
    apply AdjoinRoot.algHom_ext
    change σHom (σHom r) = r
    rw [hσr, map_neg, hσr, neg_neg]
  let σ : D ≃ₐ[L] D := AlgEquiv.ofAlgHom σHom σHom hσσ hσσ
  have hσ_r : σ r = -r := hσr
  refine ⟨σ, hσ_r, ?_⟩
  let f1 : D →ₐ[L] D × D := AlgHom.prod (AlgHom.id L D) (AlgHom.id L D)
  let f2 : D →ₐ[L] D × D := AlgHom.prod (AlgHom.id L D) σ.toAlgHom
  let ψ : (D ⊗[L] D) →ₐ[L] D × D :=
    Algebra.TensorProduct.lift f1 f2 (fun _ _ => Commute.all _ _)
  have hψ : ∀ b c : D, ψ (b ⊗ₜ[L] c) = (b * c, b * σ c) := fun b c => by
    simp [ψ, f1, f2]
  let half : L := LaurentPolynomial.C (1 / 2 : ℂ)
  have hhalf : half * (2 : L) = 1 := by
    change LaurentPolynomial.C (1 / 2 : ℂ) * LaurentPolynomial.C (2 : ℂ) = 1
    rw [← map_mul]; norm_num
  have hhalfD : algebraMap L D half * (2 : D) = 1 := by
    calc algebraMap L D half * (2 : D)
        = algebraMap L D half * algebraMap L D 2 := by rw [map_ofNat]
      _ = algebraMap L D (half * 2) := (map_mul _ _ _).symm
      _ = 1 := by rw [hhalf, map_one]
  let rinv : D := algebraMap L D (LaurentPolynomial.T (-1)) * r
  have hrinv_mul : rinv * r = 1 := by
    calc rinv * r = algebraMap L D (LaurentPolynomial.T (-1)) * r ^ 2 := by ring
      _ = algebraMap L D (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1) := by rw [hr2, map_mul]
      _ = 1 := by rw [invT_mul_T, map_one]
  let e1 : D ⊗[L] D := (algebraMap L D half ⊗ₜ[L] (1 : D)) * (1 ⊗ₜ[L] 1 + rinv ⊗ₜ[L] r)
  let e2 : D ⊗[L] D := (algebraMap L D half ⊗ₜ[L] (1 : D)) * (1 ⊗ₜ[L] 1 - rinv ⊗ₜ[L] r)
  let inv : D × D → D ⊗[L] D := fun p => (p.1 ⊗ₜ[L] (1 : D)) * e1 + (p.2 ⊗ₜ[L] (1 : D)) * e2
  have hψ_e1 : ψ e1 = (1, 0) := by
    rw [map_mul, map_add, hψ, hψ, hψ]
    ext
    · simp only [Prod.fst_mul, Prod.fst_add, mul_one, one_mul, hrinv_mul]
      rwa [one_add_one_eq_two]
    · simp only [Prod.snd_mul, Prod.snd_add, map_one, mul_one, hσ_r, mul_neg,
        hrinv_mul, add_neg_cancel, mul_zero]
  have hψ_e2 : ψ e2 = (0, 1) := by
    rw [map_mul, map_sub, hψ, hψ, hψ]
    ext
    · simp only [Prod.fst_mul, Prod.fst_sub, mul_one, one_mul, hrinv_mul, sub_self, mul_zero]
    · simp only [Prod.snd_mul, Prod.snd_sub, map_one, mul_one, hσ_r, mul_neg,
        hrinv_mul, sub_neg_eq_add]
      rwa [one_add_one_eq_two]
  have hright : Function.RightInverse inv ψ := fun ⟨x, y⟩ => by
    simp only [inv, map_add, map_mul, hψ, hψ_e1, hψ_e2, map_one, mul_one]
    ext <;> simp
  have hpb : ∀ c : D, ∃ a₀ a₁ : L, c = algebraMap L D a₀ + algebraMap L D a₁ * r := by
    let pb : PowerBasis L D := AdjoinRoot.powerBasis' monic_f
    intro c
    have hd : pb.dim = 2 := by simp [pb, AdjoinRoot.powerBasis'_dim]
    let repr := pb.basis.repr c
    refine ⟨repr ⟨0, by omega⟩, repr ⟨1, by omega⟩, ?_⟩
    have hc := (pb.basis.sum_repr c).symm
    have hsum : ∑ i : Fin pb.dim, repr i • pb.basis i =
        repr ⟨0, by omega⟩ • pb.basis ⟨0, by omega⟩ +
        repr ⟨1, by omega⟩ • pb.basis ⟨1, by omega⟩ := by
      have hfin : (Finset.univ : Finset (Fin pb.dim)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext ⟨i, hi⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff]
        have hi2 : i < 2 := hd ▸ hi
        omega
      rw [hfin, Finset.sum_pair (by intro h; have h1 := congrArg Fin.val h; simp at h1)]
    rw [hc, hsum]
    simp [pb, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, Algebra.smul_def, r]
  have hadd_inv : ∀ p q : D × D, inv (p + q) = inv p + inv q := by
    intro ⟨p1, p2⟩ ⟨q1, q2⟩
    simp only [inv, Prod.fst_add, Prod.snd_add, TensorProduct.add_tmul, add_mul]
    abel
  have he1_add : e1 + e2 = 1 := by
    simp only [e1, e2, ← mul_add, add_add_sub_cancel]
    have htwo : (1 : D) ⊗ₜ[L] (1 : D) + (1 : D) ⊗ₜ[L] (1 : D) = (2 : D) ⊗ₜ[L] (1 : D) := by
      rw [← TensorProduct.add_tmul, one_add_one_eq_two]
    rw [htwo, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hhalfD]
    rfl
  have he1_sub : e1 - e2 = rinv ⊗ₜ[L] r := by
    simp only [e1, e2, ← mul_sub, add_sub_sub_cancel]
    have htwo : rinv ⊗ₜ[L] r + rinv ⊗ₜ[L] r = ((2 : D) ⊗ₜ[L] (1 : D)) * (rinv ⊗ₜ[L] r) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← TensorProduct.add_tmul, two_mul]
    rw [htwo, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hhalfD]
    exact one_mul (rinv ⊗ₜ[L] r)
  have hleft_tmul : ∀ b c : D, inv (ψ (b ⊗ₜ[L] c)) = b ⊗ₜ[L] c := by
    intro b c
    obtain ⟨a₀, a₁, rfl⟩ := hpb c
    have h0 : inv (ψ (b ⊗ₜ[L] (1 : D))) = b ⊗ₜ[L] 1 := by
      have : inv (ψ (b ⊗ₜ[L] (1 : D))) = (b ⊗ₜ[L] (1 : D)) * (e1 + e2) := by
        rw [hψ, map_one, mul_one]
        change (b ⊗ₜ[L] (1 : D)) * e1 + (b ⊗ₜ[L] (1 : D)) * e2 = (b ⊗ₜ[L] (1 : D)) * (e1 + e2)
        rw [mul_add]
      rw [this, he1_add, mul_one]
    have h1 : inv (ψ (b ⊗ₜ[L] r)) = b ⊗ₜ[L] r := by
      have : inv (ψ (b ⊗ₜ[L] r)) = ((b * r) ⊗ₜ[L] (1 : D)) * (e1 - e2) := by
        rw [hψ, hσ_r, mul_neg]
        change ((b * r) ⊗ₜ[L] (1 : D)) * e1 + ((-(b * r)) ⊗ₜ[L] (1 : D)) * e2 =
          ((b * r) ⊗ₜ[L] (1 : D)) * (e1 - e2)
        rw [TensorProduct.neg_tmul, neg_mul, ← sub_eq_add_neg, mul_sub]
      rw [this, he1_sub, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      congr 1
      calc b * r * rinv = b * (rinv * r) := by ring
        _ = b := by rw [hrinv_mul, mul_one]
    have hlin : ∀ (a : L) (x : D), inv (ψ (b ⊗ₜ[L] (algebraMap L D a * x))) =
        (algebraMap L D a ⊗ₜ[L] (1 : D)) * inv (ψ (b ⊗ₜ[L] x)) := by
      intro a x
      change inv (b * (algebraMap L D a * x), b * σ (algebraMap L D a * x)) =
        (algebraMap L D a ⊗ₜ[L] (1 : D)) * inv (b * x, b * σ x)
      rw [map_mul, σ.commutes a]
      have hfst : b * (algebraMap L D a * x) = algebraMap L D a * (b * x) := by ring
      have hsnd : b * (algebraMap L D a * σ x) = algebraMap L D a * (b * σ x) := by ring
      rw [hfst, hsnd]
      change ((algebraMap L D a * (b * x)) ⊗ₜ[L] (1 : D)) * e1 +
          ((algebraMap L D a * (b * σ x)) ⊗ₜ[L] (1 : D)) * e2 =
        (algebraMap L D a ⊗ₜ[L] (1 : D)) * (((b * x) ⊗ₜ[L] (1 : D)) * e1 + ((b * σ x) ⊗ₜ[L] (1 : D)) * e2)
      have h1' : ((algebraMap L D a * (b * x)) ⊗ₜ[L] (1 : D)) * e1 =
          (algebraMap L D a ⊗ₜ[L] (1 : D)) * (((b * x) ⊗ₜ[L] (1 : D)) * e1) := by
        symm
        rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      have h2' : ((algebraMap L D a * (b * σ x)) ⊗ₜ[L] (1 : D)) * e2 =
          (algebraMap L D a ⊗ₜ[L] (1 : D)) * (((b * σ x) ⊗ₜ[L] (1 : D)) * e2) := by
        symm
        rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [mul_add, h1', h2']
    rw [TensorProduct.tmul_add, map_add, hadd_inv]
    rw [show algebraMap L D a₀ = algebraMap L D a₀ * 1 by rw [mul_one]]
    rw [hlin a₀ 1, hlin a₁ r, h0, h1]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have sm1 : (algebraMap L D a₀ * b) ⊗ₜ[L] (1 : D) = b ⊗ₜ[L] (algebraMap L D a₀ * 1) := by
      rw [← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def]
    have sm2 : (algebraMap L D a₁ * b) ⊗ₜ[L] r = b ⊗ₜ[L] (algebraMap L D a₁ * r) := by
      rw [← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def]
    rw [sm1, sm2]
  have hleft : Function.LeftInverse inv ψ := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp [inv]
    | tmul b c => exact hleft_tmul b c
    | add x y hx hy => rw [map_add, hadd_inv, hx, hy]
  exact ⟨AlgEquiv.ofBijective ψ ⟨hleft.injective, hright.surjective⟩, hψ⟩

private lemma no_section : IsEmpty (D →ₐ[L] L) := by
  refine ⟨fun φ => ?_⟩
  let p : L := φ (AdjoinRoot.root f)
  have hp2 : p ^ 2 = LaurentPolynomial.T 1 := by
    have h1 := congrArg φ root_sq
    rw [map_pow] at h1
    exact h1.trans (φ.commutes (LaurentPolynomial.T 1))
  have hp_eq : ∃ (q : ℂ[X]) (n : ℕ), p = Polynomial.toLaurent q * LaurentPolynomial.T (-(n : ℤ)) := by
    induction p using LaurentPolynomial.induction_on_mul_T with
    | _ q n => exact ⟨q, n, rfl⟩
  obtain ⟨q, n, hpn⟩ := hp_eq
  rw [hpn] at hp2
  have hq2 : q ^ 2 = X ^ (2 * n + 1) := by
    refine (Polynomial.toLaurent_inj _ _).mp ?_
    rw [map_pow, map_pow, Polynomial.toLaurent_X]
    calc Polynomial.toLaurent q ^ 2
        = (Polynomial.toLaurent q * LaurentPolynomial.T (-(n : ℤ))) ^ 2 *
            LaurentPolynomial.T (2 * (n : ℤ)) := by
            rw [mul_pow, sq (LaurentPolynomial.T (-(n : ℤ))), ← LaurentPolynomial.T_add,
              mul_assoc, ← LaurentPolynomial.T_add]
            have : -(n : ℤ) + -(n : ℤ) + 2 * (n : ℤ) = 0 := by ring
            rw [this, LaurentPolynomial.T_zero, mul_one]
      _ = LaurentPolynomial.T 1 * LaurentPolynomial.T (2 * (n : ℤ)) := by rw [hp2]
      _ = LaurentPolynomial.T (1 + 2 * (n : ℤ)) := by rw [← LaurentPolynomial.T_add]
      _ = LaurentPolynomial.T ((2 * n + 1 : ℕ) * 1) := by congr 1; push_cast; ring
      _ = LaurentPolynomial.T 1 ^ (2 * n + 1) := (LaurentPolynomial.T_pow 1 (2 * n + 1)).symm
  have hdeg := congrArg Polynomial.natDegree hq2
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_pow] at hdeg
  omega

end MO340238

theorem OMA.solution : type_of% @OMA.S_mo_340238.main :=
  ⟨MO340238.zariski_cocycle_trivial, inferInstance, MO340238.etale_line_double,
    MO340238.faithfullyFlat_line_double, MO340238.torsor_data, MO340238.no_section⟩

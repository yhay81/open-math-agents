import OMAStatements.S_mo_404156
import Mathlib

namespace OMA.S_mo_404156.Proof

open TensorProduct WittVector

private lemma perfectRing_of_finite {p : ℕ} [Fact p.Prime] {k L : Type}
    [Field k] [Field L] [CharP k p] [CharP L p] [PerfectRing k p]
    [Algebra k L] [FiniteDimensional k L] : PerfectRing L p := by
  let b := Module.finBasis k L
  have hinj : Function.Injective (frobenius L p) := (frobenius L p).injective
  have hk_surj : Function.Surjective (fun x : k => x ^ p) :=
    (PerfectRing.bijective_frobenius (R := k) (p := p)).2
  have hli : LinearIndependent k (fun i => (b i) ^ p) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    choose c hc using fun i => hk_surj (g i)
    dsimp only at hc
    have hfr : frobenius L p (∑ i, c i • b i) = ∑ i, g i • (b i) ^ p := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul, frobenius_def, frobenius_def, ← map_pow, hc i,
          ← Algebra.smul_def]
    have hpow : (∑ i, c i • b i) ^ p = 0 := by
      change frobenius L p (∑ i, c i • b i) = 0
      rw [hfr, hg]
    have h0 : ∑ i, c i • b i = 0 := eq_zero_of_pow_eq_zero hpow
    intro i
    have hci : c i = 0 := (Fintype.linearIndependent_iff.1 b.linearIndependent) c h0 i
    rw [← hc i, hci, zero_pow (Fact.out : p.Prime).ne_zero]
  haveI : Nonempty (Fin (Module.finrank k L)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hcard : Fintype.card (Fin (Module.finrank k L)) = Module.finrank k L := Fintype.card_fin _
  let b' : Module.Basis (Fin (Module.finrank k L)) k L :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard
  refine ⟨⟨hinj, fun x => ?_⟩⟩
  let g := b'.repr x
  have hx : x = ∑ i, g i • (b i) ^ p := by
    have := b'.sum_repr x
    simpa [b', g] using this.symm
  choose c hc using fun i => hk_surj (g i)
  dsimp only at hc
  refine ⟨∑ i, c i • b i, ?_⟩
  change (∑ i, c i • b i) ^ p = x
  rw [hx, show (∑ i, c i • b i) ^ p = frobenius L p (∑ i, c i • b i) from rfl, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul, frobenius_def, frobenius_def, ← map_pow, hc i, ← Algebra.smul_def]

private lemma coeff_zero_eq_zero_iff_dvd_p {p : ℕ} [Fact p.Prime] {R : Type}
    [CommRing R] [CharP R p] [PerfectRing R p] (x : WittVector p R) :
    x.coeff 0 = 0 ↔ ∃ y : WittVector p R, x = y * (p : WittVector p R) := by
  constructor
  · intro hx0
    let z : WittVector p R := WittVector.mk p (fun n => x.coeff (n + 1))
    have hv : verschiebung z = x := by
      ext n
      cases n with
      | zero => rw [verschiebung_coeff_zero, hx0]
      | succ n => rw [verschiebung_coeff_succ]; rfl
    let y : WittVector p R := (frobeniusEquiv p R).symm z
    refine ⟨y, ?_⟩
    rw [← verschiebung_frobenius y]
    have hfy : frobenius y = z := (frobeniusEquiv p R).apply_symm_apply z
    rw [hfy, hv]
  · rintro ⟨y, rfl⟩
    exact mul_charP_coeff_zero y

private lemma mul_p_eq_zero_iff {p : ℕ} [Fact p.Prime] {L : Type}
    [Field L] [CharP L p] (x : WittVector p L) :
    x * (p : WittVector p L) = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext n
    have hn := congrArg (fun z : WittVector p L => z.coeff (n + 1)) h
    rw [mul_charP_coeff_succ, zero_coeff] at hn
    rw [zero_coeff]
    exact eq_zero_of_pow_eq_zero hn
  · rintro rfl; exact zero_mul _

private lemma coeff_lt_zero_iff_dvd_p_pow {p : ℕ} [Fact p.Prime] {R : Type}
    [CommRing R] [CharP R p] [PerfectRing R p] (n : ℕ) (x : WittVector p R) :
    (∀ m < n, x.coeff m = 0) ↔ ∃ y : WittVector p R, x = y * (p : WittVector p R) ^ n := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.not_lt_zero, IsEmpty.forall_iff, forall_const, pow_zero, mul_one, true_iff]
    exact ⟨x, rfl⟩
  | succ n ih =>
    constructor
    · intro hx
      obtain ⟨z, hz⟩ := (coeff_zero_eq_zero_iff_dvd_p x).1 (hx 0 (Nat.zero_lt_succ n))
      have hz_lt : ∀ m < n, z.coeff m = 0 := by
        intro m hm
        have h1 : (z * (p : WittVector p R)).coeff (m + 1) = 0 := by
          rw [← hz]; exact hx (m + 1) (Nat.succ_lt_succ hm)
        rw [mul_charP_coeff_succ] at h1
        have hbij := (PerfectRing.bijective_frobenius (R := R) (p := p)).1
        exact hbij (by simpa [zero_pow (Fact.out : p.Prime).ne_zero] using h1)
      obtain ⟨y, hy⟩ := (ih z).1 hz_lt
      exact ⟨y, by rw [hz, hy, pow_succ, mul_assoc]⟩
    · rintro ⟨y, rfl⟩ m hm
      exact mul_pow_charP_coeff_zero y hm

private lemma part1 (p : ℕ) [Fact p.Prime] (k L : Type) [Field k] [Field L]
    [CharP k p] [CharP L p] [PerfectRing k p] [Algebra k L] [FiniteDimensional k L] :
    letI : Algebra (WittVector p k) (WittVector p L) := (WittVector.map (algebraMap k L)).toAlgebra
    Module.Free (WittVector p k) (WittVector p L) ∧
    Module.Finite (WittVector p k) (WittVector p L) ∧
    Module.finrank (WittVector p k) (WittVector p L) = Module.finrank k L := by
  letI : Algebra (WittVector p k) (WittVector p L) := (WittVector.map (algebraMap k L)).toAlgebra
  letI : PerfectRing L p := perfectRing_of_finite (p := p) (k := k) (L := L)
  let d := Module.finrank k L
  let b : Module.Basis (Fin d) k L := Module.finBasis k L
  let e : Fin d → WittVector p L := fun i => teichmuller p (b i)
  let φ : (Fin d → WittVector p k) →ₗ[WittVector p k] WittVector p L :=
    { toFun := fun c => ∑ i : Fin d, c i • e i
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [Finset.smul_sum, smul_smul] }
  have hconst_φ : ∀ c : Fin d → WittVector p k,
      (φ c).coeff 0 = ∑ i : Fin d, algebraMap k L ((c i).coeff 0) * b i := by
    intro c
    change (constantCoeff (∑ i : Fin d, WittVector.map (algebraMap k L) (c i) * teichmuller p (b i))) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, constantCoeff_apply, constantCoeff_apply, map_coeff, teichmuller_coeff_zero]
  have hinj : Function.Injective φ := by
    have hcoeff : ∀ (n : ℕ) (c : Fin d → WittVector p k), φ c = 0 → ∀ i, (c i).coeff n = 0 := by
      intro n
      induction n with
      | zero =>
        intro c hc
        have h0 : ∑ i : Fin d, (c i).coeff 0 • b i = 0 := by
          have := hconst_φ c
          rw [hc, zero_coeff] at this
          simpa [Algebra.smul_def] using this.symm
        exact Fintype.linearIndependent_iff.1 b.linearIndependent _ h0
      | succ n ih =>
        intro c hc
        have hc0 : ∀ i, (c i).coeff 0 = 0 := by
          have h0 : ∑ i : Fin d, (c i).coeff 0 • b i = 0 := by
            have := hconst_φ c
            rw [hc, zero_coeff] at this
            simpa [Algebra.smul_def] using this.symm
          exact Fintype.linearIndependent_iff.1 b.linearIndependent _ h0
        choose g hg using fun i => (coeff_zero_eq_zero_iff_dvd_p (c i)).1 (hc0 i)
        have hφg_p : φ g * (p : WittVector p L) = 0 := by
          rw [← hc]
          change (∑ i : Fin d, WittVector.map (algebraMap k L) (g i) * e i) * p =
            ∑ i : Fin d, WittVector.map (algebraMap k L) (c i) * e i
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hg i, map_mul, map_natCast]
          ring
        have hφg : φ g = 0 := (mul_p_eq_zero_iff (φ g)).1 hφg_p
        intro i
        rw [hg i, mul_charP_coeff_succ, ih g hφg i, zero_pow (Fact.out : p.Prime).ne_zero]
    rw [injective_iff_map_eq_zero]
    intro c hc
    funext i
    ext n
    rw [Pi.zero_apply, zero_coeff]
    exact hcoeff n c hc i
  have hsurj : Function.Surjective φ := by
    intro y
    have hrem0 : ∀ r : WittVector p L,
        (r - ∑ i : Fin d, teichmuller p (b.repr (r.coeff 0) i) • e i).coeff 0 = 0 := by
      intro r
      let a : Fin d → k := fun i => b.repr (r.coeff 0) i
      rw [← constantCoeff_apply, map_sub, constantCoeff_apply]
      have hterm : constantCoeff (∑ i : Fin d, teichmuller p (a i) • e i) =
          (φ (fun i => teichmuller p (a i))).coeff 0 := rfl
      rw [hterm, hconst_φ]
      have hsum : ∑ i : Fin d, algebraMap k L ((teichmuller p (a i)).coeff 0) * b i = r.coeff 0 := by
        simpa [a, teichmuller_coeff_zero, Algebra.smul_def] using b.sum_repr (r.coeff 0)
      rw [hsum, sub_self]
    let step : WittVector p L → (Fin d → k) × WittVector p L := fun r =>
      (fun i => b.repr (r.coeff 0) i,
       Classical.choose ((coeff_zero_eq_zero_iff_dvd_p
         (r - ∑ i : Fin d, teichmuller p (b.repr (r.coeff 0) i) • e i)).1 (hrem0 r)))
    let r : ℕ → WittVector p L := fun n => Nat.rec y (fun _ prev => (step prev).2) n
    let a : ℕ → Fin d → k := fun n => (step (r n)).1
    have hstep_eq : ∀ n, r n = φ (fun i => teichmuller p (a n i)) + r (n + 1) * (p : WittVector p L) := by
      intro n
      have hspec := Classical.choose_spec
        ((coeff_zero_eq_zero_iff_dvd_p
          (r n - ∑ i : Fin d, teichmuller p (b.repr ((r n).coeff 0) i) • e i)).1 (hrem0 (r n)))
      change r n = (∑ i : Fin d, teichmuller p (b.repr ((r n).coeff 0) i) • e i) +
        Classical.choose _ * (p : WittVector p L)
      rw [← hspec]
      abel
    let cN : ℕ → (Fin d → WittVector p k) := fun n =>
      Nat.rec 0 (fun n prev i => prev i + teichmuller p (a n i) * (p : WittVector p k) ^ n) n
    have hy_eq : ∀ n, y = φ (cN n) + r n * (p : WittVector p L) ^ n := by
      intro n
      induction n with
      | zero => simp [cN, r]
      | succ n ih =>
        rw [ih, hstep_eq n, add_mul, mul_assoc, ← pow_succ']
        have hadd : cN (n + 1) = cN n + (p : WittVector p k) ^ n • fun i => teichmuller p (a n i) := by
          funext i; change cN n i + teichmuller p (a n i) * (p : WittVector p k) ^ n =
            cN n i + (p : WittVector p k) ^ n * teichmuller p (a n i); ring
        have hlin : φ (cN (n + 1)) = φ (cN n) + φ (fun i => teichmuller p (a n i)) * (p : WittVector p L) ^ n := by
          rw [hadd, map_add, map_smul]
          congr 1
          change WittVector.map (algebraMap k L) ((p : WittVector p k) ^ n) * _ = _
          rw [map_pow, map_natCast, mul_comm]
        rw [hlin]
        ring
    have htrunc_step : ∀ (n : ℕ) (i : Fin d),
        truncate n (cN (n + 1) i) = truncate n (cN n i) := by
      intro n i
      change truncate n (cN n i + teichmuller p (a n i) * (p : WittVector p k) ^ n) = _
      rw [map_add, map_mul]
      have hp0 : truncate n ((p : WittVector p k) ^ n) = 0 := by
        ext ⟨m, hm⟩
        rw [TruncatedWittVector.coeff_zero, coeff_truncate]
        exact coeff_p_pow_eq_zero (p := p) (R := k) (ne_of_lt hm)
      rw [hp0, mul_zero, add_zero]
    let c : Fin d → WittVector p k := fun i => WittVector.mk p (fun m => (cN (m + 1) i).coeff m)
    have hcoeff_c : ∀ (n m : ℕ) (i : Fin d), m < n → (c i).coeff m = (cN n i).coeff m := by
      intro n m i hm
      change (cN (m + 1) i).coeff m = (cN n i).coeff m
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases hmn : m = n
        · subst hmn; rfl
        · have hlt : m < n := by omega
          rw [ih hlt]
          have ht := congrArg (fun z => z.coeff ⟨m, hlt⟩) (htrunc_step n i)
          simpa [coeff_truncate] using ht.symm
    refine ⟨c, ?_⟩
    ext m
    have hdiff_c : ∀ i, ∃ v : WittVector p k, c i - cN (m + 1) i = v * (p : WittVector p k) ^ (m + 1) := by
      intro i
      apply (coeff_lt_zero_iff_dvd_p_pow (m + 1) _).1
      intro j hj
      have ht : truncate (m + 1) (c i - cN (m + 1) i) = 0 := by
        rw [map_sub]
        have h1 : truncate (m + 1) (c i) = truncate (m + 1) (cN (m + 1) i) := by
          ext ⟨s, hs⟩
          rw [coeff_truncate, coeff_truncate, hcoeff_c (m + 1) s i hs]
        rw [h1, sub_self]
      have h4 := congrArg (fun z => z.coeff ⟨j, hj⟩) ht
      rw [TruncatedWittVector.coeff_zero, coeff_truncate] at h4
      exact h4
    choose v hv using hdiff_c
    have hsub : y - φ c = (r (m + 1) - φ v) * (p : WittVector p L) ^ (m + 1) := by
      have h1 : φ c - φ (cN (m + 1)) = φ v * (p : WittVector p L) ^ (m + 1) := by
        rw [← map_sub]
        have : c - cN (m + 1) = (p : WittVector p k) ^ (m + 1) • v := by
          funext i; rw [Pi.sub_apply, hv i, Pi.smul_apply, smul_eq_mul, mul_comm]
        rw [this, map_smul]
        change WittVector.map (algebraMap k L) ((p : WittVector p k) ^ (m + 1)) * φ v = _
        rw [map_pow, map_natCast, mul_comm]
      have h2 : y - φ (cN (m + 1)) = r (m + 1) * (p : WittVector p L) ^ (m + 1) := by
        rw [hy_eq (m + 1)]; ring
      linear_combination h2 - h1
    have ht0 : truncate (m + 1) (y - φ c) = 0 := by
      rw [hsub]
      ext ⟨j, hj⟩
      rw [TruncatedWittVector.coeff_zero, coeff_truncate]
      exact mul_pow_charP_coeff_zero _ hj
    have hteq : truncate (m + 1) y = truncate (m + 1) (φ c) := sub_eq_zero.1 (by rwa [map_sub] at ht0)
    have := congrArg (fun z => z.coeff ⟨m, Nat.lt_succ_self m⟩) hteq
    simpa [coeff_truncate] using this.symm
  let eqv : (Fin d → WittVector p k) ≃ₗ[WittVector p k] WittVector p L :=
    LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩
  let bW : Module.Basis (Fin d) (WittVector p k) (WittVector p L) :=
    (Pi.basisFun (WittVector p k) (Fin d)).map eqv
  exact ⟨Module.Free.of_basis bW, Module.Finite.of_basis bW, by
    rw [Module.finrank_eq_card_basis bW, Fintype.card_fin]⟩

private lemma part2 {R F : Type} [CommRing R] [AddCommGroup F] [Module R F]
    {d : ℕ} (b : Module.Basis (Fin d) R F)
    (M : ℕ → Type) [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]
    (f : ∀ n, M (n + 1) →ₗ[R] M n) :
    Function.Injective (limTensorMap R F M f) ∧
    ∀ y : ∀ n, M n ⊗[R] F,
      y ∈ LinearMap.range (limTensorMap R F M f) ↔
        y ∈ towerLim R (fun n => M n ⊗[R] F) (fun n => (f n).rTensor F) := by
  let eTens (N : Type) [AddCommGroup N] [Module R N] : (N ⊗[R] F) ≃ₗ[R] (Fin d → N) :=
    LinearEquiv.ofLinearMap
      (TensorProduct.lift
        { toFun := fun n =>
            { toFun := fun x i => b.repr x i • n
              map_add' := fun x y => by funext i; simp [add_smul]
              map_smul' := fun r x => by funext i; simp [smul_smul] }
          map_add' := fun n₁ n₂ => by apply LinearMap.ext; intro x; funext i; simp [smul_add]
          map_smul' := fun r n => by
            apply LinearMap.ext; intro x; funext i
            change b.repr x i • (r • n) = r • (b.repr x i • n)
            rw [smul_comm] })
      { toFun := fun g => ∑ i : Fin d, g i ⊗ₜ[R] b i
        map_add' := fun g₁ g₂ => by simp [add_tmul, Finset.sum_add_distrib]
        map_smul' := fun r g => by simp [smul_tmul', Finset.smul_sum] }
      (by
        apply LinearMap.ext; intro g; funext i
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
          TensorProduct.lift.tmul, LinearMap.id_apply]
        rw [Finset.sum_apply, Finset.sum_eq_single i]
        · simp [b.repr_self]
        · intro j _ hj
          simp [b.repr_self, Finsupp.single_eq_of_ne hj.symm]
        · intro h; exact absurd (Finset.mem_univ i) h)
      (by
        apply TensorProduct.ext'
        intro n x
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
          TensorProduct.lift.tmul, LinearMap.id_apply]
        conv_rhs => rw [← b.sum_repr x]
        rw [tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_tmul])
  have heTens_nat : ∀ (n : ℕ) (z : M (n + 1) ⊗[R] F) (i : Fin d),
      eTens (M n) ((f n).rTensor F z) i = f n (eTens (M (n + 1)) z i) := by
    intro n z i
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul m x => simp [eTens, map_smul]
    | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
  have hcomp : ∀ (x : ↥(towerLim R M f) ⊗[R] F) (n : ℕ) (i : Fin d),
      eTens (M n) (limTensorMap R F M f x n) i = (eTens (↥(towerLim R M f)) x i).1 n := by
    intro x n i
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m u => simp [limTensorMap, eTens]
    | add x₁ x₂ h₁ h₂ => simp [map_add, h₁, h₂]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply (eTens (↥(towerLim R M f))).injective
    rw [map_zero]
    funext i
    apply Subtype.ext
    funext n
    rw [Pi.zero_apply, Submodule.coe_zero, Pi.zero_apply, ← hcomp x n i, hx, Pi.zero_apply,
        map_zero, Pi.zero_apply]
  · intro y
    constructor
    · rintro ⟨x, rfl⟩
      change LinearMap.pi (fun n =>
        ((f n).rTensor F).comp (LinearMap.proj (R := R) (φ := fun k => M k ⊗[R] F) (n + 1)) -
        LinearMap.proj (R := R) (φ := fun k => M k ⊗[R] F) n)
        (limTensorMap R F M f x) = 0
      funext n
      change (f n).rTensor F (limTensorMap R F M f x (n + 1)) -
        limTensorMap R F M f x n = 0
      apply (eTens (M n)).injective
      rw [map_sub, map_zero]
      funext i
      rw [Pi.sub_apply, Pi.zero_apply, heTens_nat, hcomp, hcomp]
      have hmem := (eTens (↥(towerLim R M f)) x i).2
      exact congrFun hmem n
    · intro hy
      have hy_i : ∀ i : Fin d, (fun n => eTens (M n) (y n) i) ∈ towerLim R M f := by
        intro i
        change LinearMap.pi (fun n =>
          (f n).comp (LinearMap.proj (R := R) (n + 1)) - LinearMap.proj (R := R) n)
          (fun n => eTens (M n) (y n) i) = 0
        funext n
        have hyn : (f n).rTensor F (y (n + 1)) = y n := sub_eq_zero.1 (congrFun hy n)
        change f n (eTens (M (n + 1)) (y (n + 1)) i) - eTens (M n) (y n) i = 0
        rw [← heTens_nat, hyn, sub_self]
      let g : Fin d → ↥(towerLim R M f) := fun i => ⟨fun n => eTens (M n) (y n) i, hy_i i⟩
      refine ⟨(eTens (↥(towerLim R M f))).symm g, ?_⟩
      funext n
      apply (eTens (M n)).injective
      funext i
      rw [hcomp, LinearEquiv.apply_symm_apply]

theorem solution : ∀ (p : ℕ) [Fact p.Prime] (k L : Type) [Field k] [Field L] [CharP k p] [CharP L p]
    [PerfectRing k p] [Algebra k L] [FiniteDimensional k L],
    letI : Algebra (WittVector p k) (WittVector p L) := (WittVector.map (algebraMap k L)).toAlgebra
    (Module.Free (WittVector p k) (WittVector p L) ∧
      Module.Finite (WittVector p k) (WittVector p L) ∧
      Module.finrank (WittVector p k) (WittVector p L) = Module.finrank k L) ∧
    ∀ (M : ℕ → Type) [∀ n, AddCommGroup (M n)] [∀ n, Module (WittVector p k) (M n)]
      (f : ∀ n, M (n + 1) →ₗ[WittVector p k] M n),
      Function.Injective (limTensorMap (WittVector p k) (WittVector p L) M f) ∧
      ∀ y : ∀ n, M n ⊗[WittVector p k] WittVector p L,
        y ∈ LinearMap.range (limTensorMap (WittVector p k) (WittVector p L) M f) ↔
          y ∈ towerLim (WittVector p k) (fun n => M n ⊗[WittVector p k] WittVector p L)
            (fun n => (f n).rTensor (WittVector p L)) := by
  intro p _ k L _ _ _ _ _ _ _
  letI : Algebra (WittVector p k) (WittVector p L) := (WittVector.map (algebraMap k L)).toAlgebra
  have h1 := part1 p k L
  haveI : Module.Free (WittVector p k) (WittVector p L) := h1.1
  haveI : Module.Finite (WittVector p k) (WittVector p L) := h1.2.1
  let b : Module.Basis (Fin (Module.finrank (WittVector p k) (WittVector p L)))
      (WittVector p k) (WittVector p L) := Module.finBasis (WittVector p k) (WittVector p L)
  exact ⟨h1, fun M _ _ f => part2 b M f⟩

end OMA.S_mo_404156.Proof

theorem OMA.solution : type_of% @OMA.S_mo_404156.main :=
  OMA.S_mo_404156.Proof.solution

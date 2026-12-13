import OMAStatements.S_mo_306116
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Basic

namespace OMA.S_mo_306116

private lemma d_wedge_closed {Ω : ℕ → Type} [∀ k, AddCommGroup (Ω k)] [∀ k, Module ℝ (Ω k)]
    (d : ∀ k, Ω k →ₗ[ℝ] Ω (k + 1))
    (wedge : ∀ {p q}, Ω p →ₗ[ℝ] Ω q →ₗ[ℝ] Ω (p + q))
    (hleib : ∀ p q (α : Ω p) (β : Ω q),
      d (p + q) (wedge α β) =
        (cast (congrArg Ω (by omega)) (wedge (d p α) β)) +
        ((-1 : ℝ) ^ p) • (wedge α (d q β)))
    (ω : Ω 2) (hω : d 2 ω = 0) (k : ℕ) (α : Ω k) :
    wedge (d k α) ω = d (k + 2) (wedge α ω) := by
  have h := hleib k 2 α ω
  rw [hω, map_zero, smul_zero, add_zero] at h
  exact h.symm

private lemma part1
    {Ω : ℕ → Type} [∀ k, AddCommGroup (Ω k)] [∀ k, Module ℝ (Ω k)]
    (d : ∀ k, Ω k →ₗ[ℝ] Ω (k + 1))
    (wedge : ∀ {p q}, Ω p →ₗ[ℝ] Ω q →ₗ[ℝ] Ω (p + q))
    (hd2 : ∀ k (α : Ω k), d (k + 1) (d k α) = 0)
    (hleib : ∀ p q (α : Ω p) (β : Ω q),
      d (p + q) (wedge α β) =
        (cast (congrArg Ω (by omega)) (wedge (d p α) β)) +
        ((-1 : ℝ) ^ p) • (wedge α (d q β)))
    (ω : Ω 2) (hω : d 2 ω = 0) (k : ℕ) :
    (∀ α ∈ omegaSubmodule d wedge ω k, d k α ∈ omegaSubmodule d wedge ω (k + 1)) ∧
    ∃ (ι : (Ω k ⧸ (LinearMap.ker (d k) ⊔ omegaSubmodule d wedge ω k)) →ₗ[ℝ]
            omegaCohomology d wedge ω k)
      (π : omegaCohomology d wedge ω k →ₗ[ℝ] stdCohomology d k),
      Function.Injective ι ∧
      LinearMap.range ι = LinearMap.ker π ∧
      (∀ α : omegaCocycles d wedge ω (k + 1),
        π (Submodule.Quotient.mk α) = Submodule.Quotient.mk ⟨α.1, α.2.2⟩) ∧
      (∀ c : stdCohomology d k, c ∈ LinearMap.range π ↔
        ∀ α : LinearMap.ker (d (k + 1)), Submodule.Quotient.mk α = c →
          ∃ β : Ω (k + 2), wedge α.1 ω = d (k + 2) β) := by
  have hmem_d : ∀ α : Ω k, d k α ∈ omegaSubmodule d wedge ω (k + 1) := fun α =>
    ⟨wedge α ω, d_wedge_closed d wedge hleib ω hω k α⟩
  refine ⟨fun α _ => hmem_d α, ?_⟩
  let ι_raw : Ω k →ₗ[ℝ] omegaCohomology d wedge ω k :=
    { toFun := fun α => Submodule.Quotient.mk ⟨d k α, ⟨hmem_d α, hd2 k α⟩⟩
      map_add' := fun α₁ α₂ => by
        rw [← Submodule.Quotient.mk_add]
        congr 1
        ext
        exact map_add (d k) α₁ α₂
      map_smul' := fun c α => by
        simp only [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        congr 1
        ext
        exact map_smul (d k) c α }
  have hι_ker : LinearMap.ker (d k) ⊔ omegaSubmodule d wedge ω k ≤ LinearMap.ker ι_raw := by
    refine sup_le ?_ ?_
    · intro α hα
      change ι_raw α = 0
      show Submodule.Quotient.mk (⟨d k α, ⟨hmem_d α, hd2 k α⟩⟩ : omegaCocycles d wedge ω (k + 1)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      have h0 : d k α = 0 := hα
      exact ⟨0, (omegaSubmodule d wedge ω k).zero_mem, by simp [h0]⟩
    · intro α hα
      change ι_raw α = 0
      show Submodule.Quotient.mk (⟨d k α, ⟨hmem_d α, hd2 k α⟩⟩ : omegaCocycles d wedge ω (k + 1)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨α, hα, rfl⟩
  let ι : (Ω k ⧸ (LinearMap.ker (d k) ⊔ omegaSubmodule d wedge ω k)) →ₗ[ℝ]
      omegaCohomology d wedge ω k :=
    Submodule.liftQ (LinearMap.ker (d k) ⊔ omegaSubmodule d wedge ω k) ι_raw hι_ker
  let π_raw : omegaCocycles d wedge ω (k + 1) →ₗ[ℝ] stdCohomology d k :=
    { toFun := fun α => Submodule.Quotient.mk ⟨α.1, α.2.2⟩
      map_add' := fun α₁ α₂ => by
        rw [← Submodule.Quotient.mk_add]
        rfl
      map_smul' := fun c α => by
        simp only [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        rfl }
  have hπ_ker :
      (omegaCoboundaries d wedge ω k).comap (omegaCocycles d wedge ω (k + 1)).subtype ≤
        LinearMap.ker π_raw := by
    rintro α ⟨γ, _, hγ⟩
    change π_raw α = 0
    show Submodule.Quotient.mk (⟨α.1, α.2.2⟩ : LinearMap.ker (d (k + 1))) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨γ, hγ⟩
  let π : omegaCohomology d wedge ω k →ₗ[ℝ] stdCohomology d k :=
    Submodule.liftQ _ π_raw hπ_ker
  refine ⟨ι, π, ?_, ?_, ?_, ?_⟩
  · -- Injective ι
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have h0 : ι_raw α = 0 := hq
    change Submodule.Quotient.mk (⟨d k α, ⟨hmem_d α, hd2 k α⟩⟩ : omegaCocycles d wedge ω (k + 1)) = 0 at h0
    rw [Submodule.Quotient.mk_eq_zero] at h0
    rcases h0 with ⟨η, hη, hηeq⟩
    rw [Submodule.Quotient.mk_eq_zero]
    have hηeq' : d k η = d k α := hηeq
    have hdiff : α - η ∈ LinearMap.ker (d k) := by
      change d k (α - η) = 0
      rw [map_sub, hηeq', sub_self]
    have heq : α = (α - η) + η := by abel
    rw [heq]
    exact Submodule.add_mem_sup hdiff hη
  · -- range ι = ker π
    ext q
    obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨γ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [← hx]
      change π (ι_raw γ) = 0
      show Submodule.Quotient.mk (⟨d k γ, hd2 k γ⟩ : LinearMap.ker (d (k + 1))) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨γ, rfl⟩
    · intro hq
      have h0 : π_raw α = 0 := hq
      change Submodule.Quotient.mk (⟨α.1, α.2.2⟩ : LinearMap.ker (d (k + 1))) = 0 at h0
      rw [Submodule.Quotient.mk_eq_zero] at h0
      rcases h0 with ⟨γ, hγ⟩
      refine ⟨Submodule.Quotient.mk γ, ?_⟩
      change ι_raw γ = Submodule.Quotient.mk α
      show Submodule.Quotient.mk (⟨d k γ, ⟨hmem_d γ, hd2 k γ⟩⟩ : omegaCocycles d wedge ω (k + 1)) =
        Submodule.Quotient.mk α
      congr 1
      ext
      exact hγ
  · intro α
    rfl
  · intro c
    constructor
    · rintro ⟨q, rfl⟩ α hα
      obtain ⟨α₀, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hα' : Submodule.Quotient.mk α =
          Submodule.Quotient.mk (⟨α₀.1, α₀.2.2⟩ : LinearMap.ker (d (k + 1))) := hα
      have hsub : α - ⟨α₀.1, α₀.2.2⟩ ∈
          (LinearMap.range (d k)).comap (LinearMap.ker (d (k + 1))).subtype := by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hα', sub_self]
      rcases hsub with ⟨γ, hγ⟩
      rcases α₀.2.1 with ⟨β₀, hβ₀⟩
      refine ⟨β₀ + wedge γ ω, ?_⟩
      have hαeq : α.1 = α₀.1 + d k γ := by
        have : α.1 - α₀.1 = d k γ := hγ.symm
        rw [← this]
        abel
      rw [hαeq, map_add, LinearMap.add_apply, hβ₀, d_wedge_closed d wedge hleib ω hω k γ, map_add]
    · intro h
      obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      have hωα : α.1 ∈ omegaSubmodule d wedge ω (k + 1) := h α rfl
      refine ⟨Submodule.Quotient.mk ⟨α.1, ⟨hωα, α.2⟩⟩, ?_⟩
      rfl

private lemma omega0R4_const (g : smoothFunR4) (hg : g ∈ omega0R4) (x y : R4) :
    g.1 x = g.1 y := by
  have hg_smooth : ContDiff ℝ ⊤ g.1 := g.2
  rcases hg with ⟨β, hβ, heq⟩
  have hdd : extDeriv (fun z => g.1 z • stdSympForm) = 0 := by
    rw [← heq]
    exact extDeriv_extDeriv hβ (by simp)
  have hfderiv_zero : ∀ z : R4, fderiv ℝ g.1 z = 0 := by
    intro z
    have hdiff_g : DifferentiableAt ℝ g.1 z := hg_smooth.differentiable (by simp) z
    have hdiff_gω : DifferentiableAt ℝ (fun u => g.1 u • stdSympForm) z :=
      hdiff_g.smul_const stdSympForm
    have hval : ∀ v : Fin 3 → R4,
        ∑ i : Fin 3, (-1 : ℝ) ^ i.val * (fderiv ℝ g.1 z (v i) * stdSympForm (i.removeNth v)) = 0 := by
      intro v
      have h0 : extDeriv (fun u => g.1 u • stdSympForm) z v = 0 := by
        rw [hdd]
        rfl
      rw [extDeriv_apply hdiff_gω v] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      congr 1
      have hfun : (fun u => (g.1 u • stdSympForm) (i.removeNth v)) =
          stdSympForm (i.removeNth v) • g.1 := by
        funext u
        change g.1 u * stdSympForm (i.removeNth v) = stdSympForm (i.removeNth v) * g.1 u
        ring
      rw [hfun, fderiv_const_smul hdiff_g, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    have hstd : ∀ v : Fin 2 → R4,
        stdSympForm v = (v 0 0 * v 1 1 - v 0 1 * v 1 0) + (v 0 2 * v 1 3 - v 0 3 * v 1 2) :=
      fun _ => rfl
    have hbasis : ∀ j : Fin 4, fderiv ℝ g.1 z (Pi.single j (1 : ℝ)) = 0 := by
      intro j
      fin_cases j
      · have h := hval ![Pi.single 0 1, Pi.single 2 1, Pi.single 3 1]
        simp [Fin.sum_univ_three, hstd, Fin.removeNth, Fin.succAbove] at h
        exact h
      · have h := hval ![Pi.single 1 1, Pi.single 2 1, Pi.single 3 1]
        simp [Fin.sum_univ_three, hstd, Fin.removeNth, Fin.succAbove] at h
        exact h
      · have h := hval ![Pi.single 2 1, Pi.single 0 1, Pi.single 1 1]
        simp [Fin.sum_univ_three, hstd, Fin.removeNth, Fin.succAbove] at h
        exact h
      · have h := hval ![Pi.single 3 1, Pi.single 0 1, Pi.single 1 1]
        simp [Fin.sum_univ_three, hstd, Fin.removeNth, Fin.succAbove] at h
        exact h
    ext w
    have hw : w = ∑ j : Fin 4, w j • Pi.single j (1 : ℝ) := by
      funext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hw, map_sum]
    simp [map_smul, hbasis]
  exact is_const_of_fderiv_eq_zero (hg_smooth.differentiable (by simp)) hfderiv_zero x y

private lemma part2_not_finite :
    ¬ Module.Finite ℝ (smoothFunR4 ⧸ (constSmoothFunR4 ⊔ omega0R4)) := by
  have hle : omega0R4 ≤ constSmoothFunR4 := fun g hg => omega0R4_const g hg
  have hsup : constSmoothFunR4 ⊔ omega0R4 = constSmoothFunR4 := sup_eq_left.mpr hle
  let fn : ℕ → smoothFunR4 := fun n =>
    ⟨fun x => (x 0) ^ (n + 1),
      show ContDiff ℝ ⊤ (fun x : R4 => (x 0) ^ (n + 1)) from
        (contDiff_apply ℝ ℝ (0 : Fin 4)).pow (n + 1)⟩
  let qn : ℕ → smoothFunR4 ⧸ (constSmoothFunR4 ⊔ omega0R4) :=
    fun n => Submodule.Quotient.mk (fn n)
  have hli : LinearIndependent ℝ qn := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have hmem : (∑ n ∈ s, c n • fn n) ∈ constSmoothFunR4 := by
      rw [← hsup, ← Submodule.Quotient.mk_eq_zero]
      change Submodule.mkQ (constSmoothFunR4 ⊔ omega0R4) (∑ n ∈ s, c n • fn n) = 0
      rw [map_sum]
      simpa [map_smul, qn] using hc
    have hzero : ∀ t : ℝ, ∑ n ∈ s, c n * t ^ (n + 1) = 0 := by
      intro t
      have hconst := hmem (Pi.single 0 t) 0
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, fn, Pi.single_eq_same, Pi.zero_apply,
        zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero] at hconst
      exact hconst
    let P : Polynomial ℝ := ∑ n ∈ s, Polynomial.C (c n) * Polynomial.X ^ (n + 1)
    have hP0 : P = 0 := by
      apply Polynomial.funext
      intro t
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
      exact hzero t
    have hcoeff : P.coeff (i + 1) = c i := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi
        simp [hbi.symm]
      · intro hni
        exact (hni hi).elim
    rw [← hcoeff, hP0, Polynomial.coeff_zero]
  intro hfin
  have h1 : Cardinal.aleph0 ≤ Module.rank ℝ (smoothFunR4 ⧸ (constSmoothFunR4 ⊔ omega0R4)) := by
    simpa using hli.cardinal_le_rank
  have h2 : Module.rank ℝ (smoothFunR4 ⧸ (constSmoothFunR4 ⊔ omega0R4)) < Cardinal.aleph0 :=
    Module.rank_lt_aleph0 ℝ _
  exact not_lt_of_ge h1 h2

end OMA.S_mo_306116

theorem OMA.solution : type_of% @OMA.S_mo_306116.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro Ω _ _ d wedge hd2 hleib ω hω k
    exact OMA.S_mo_306116.part1 d wedge hd2 hleib ω hω k
  · exact OMA.S_mo_306116.omega0R4_const
  · exact OMA.S_mo_306116.part2_not_finite

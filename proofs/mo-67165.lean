import OMAStatements.S_mo_67165
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Algebra.MonoidAlgebra.Basic

open MonoidAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_67165.main := by
  intro G _ _ _ _
  constructor
  · intro n B _ q hq
    have hconn : IsPreconnected (stdSimplex ℝ (Fin (n + 2))) :=
      (convex_stdSimplex ℝ (Fin (n + 2))).isPreconnected
    haveI : PreconnectedSpace (OMA.S_mo_67165.Delta (n + 1)) :=
      Subtype.preconnectedSpace hconn
    haveI : Nonempty (OMA.S_mo_67165.Delta (n + 1)) :=
      ⟨⟨Pi.single 0 1, single_mem_stdSimplex ℝ (0 : Fin (n + 2))⟩⟩
    have hconst : ∀ f : C(OMA.S_mo_67165.Delta (n + 1), G),
        ∃ g : G, f = ContinuousMap.const _ g := by
      intro f
      let x0 : OMA.S_mo_67165.Delta (n + 1) := Classical.arbitrary _
      refine ⟨f x0, ContinuousMap.ext fun x => ?_⟩
      have hcl : IsClopen (f ⁻¹' {f x0}) := (isClopen_discrete {f x0}).preimage f.continuous
      rcases isClopen_iff.mp hcl with h | h
      · exact absurd (show x0 ∈ (∅ : Set _) by rw [← h]; rfl) (Set.notMem_empty _)
      · exact Set.mem_singleton_iff.mp (show x ∈ f ⁻¹' {f x0} by rw [h]; trivial)
    apply AddMonoidHom.ext
    intro a
    change q a = 0
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | single f r =>
      obtain ⟨g, rfl⟩ := hconst f
      have hr : (single (ContinuousMap.const (OMA.S_mo_67165.Delta (n + 1)) g) r :
          MonoidAlgebra ℤ C(OMA.S_mo_67165.Delta (n + 1), G)) =
          r • single (ContinuousMap.const _ g) (1 : ℤ) := by
        ext k; simp [MonoidAlgebra.coeff_single_apply, smul_eq_mul]
      rw [hr, map_zsmul, hq g, zsmul_zero]
  · intro A _ j huniv
    have : Unique (OMA.S_mo_67165.Delta 0) :=
      { default := ⟨fun _ => 1, by
          refine ⟨fun _ => by norm_num, by simp⟩⟩
        uniq := fun ⟨v, _, hsum⟩ => by
          ext i
          have hi : i = 0 := Fin.eq_zero i
          subst hi
          simp at hsum
          exact hsum }
    let eC : C(OMA.S_mo_67165.Delta 0, G) ≃* G :=
      { toFun := fun f => f default
        invFun := fun g => ContinuousMap.const _ g
        left_inv := fun f => ContinuousMap.ext fun x => by
          rw [Subsingleton.elim x default]; rfl
        right_inv := fun g => rfl
        map_mul' := fun f g => rfl }
    let eM : MonoidAlgebra ℤ C(OMA.S_mo_67165.Delta 0, G) ≃+* MonoidAlgebra ℤ G :=
      MonoidAlgebra.domCongr ℤ ℤ eC
    let φ : MonoidAlgebra ℤ G →+* A :=
      MonoidAlgebra.liftNCRingHom (Int.castRingHom A) j (fun z y => Int.commute_cast (j y) z |>.symm)
    obtain ⟨u, hu, hu_uniq⟩ := huniv (MonoidAlgebra ℤ G) (fun g => single g (1 : ℤ))
    have hleft : u.comp φ.toAddMonoidHom = AddMonoidHom.id (MonoidAlgebra ℤ G) := by
      apply AddMonoidHom.ext
      intro a
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        change u (φ (x + y)) = x + y
        rw [map_add, map_add]
        exact congrArg₂ (· + ·) hx hy
      | single g r =>
        change u (φ (single g r)) = single g r
        have hsr : (single g r : MonoidAlgebra ℤ G) = r • single g (1 : ℤ) := by
          ext k; simp [MonoidAlgebra.coeff_single_apply, smul_eq_mul]
        rw [hsr, map_zsmul, map_zsmul]
        simp [φ, MonoidAlgebra.liftNCRingHom_single, hu]
    have hright : φ.toAddMonoidHom.comp u = AddMonoidHom.id A := by
      obtain ⟨_, _, hAuniq⟩ := huniv A j
      have h1 := hAuniq (φ.toAddMonoidHom.comp u) (fun g => by
        change φ (u (j g)) = j g
        rw [hu g]
        simp [φ, MonoidAlgebra.liftNCRingHom_single])
      have h2 := hAuniq (AddMonoidHom.id A) (fun _ => rfl)
      exact h1.trans h2.symm
    let eA : MonoidAlgebra ℤ G ≃+* A :=
      RingEquiv.ofBijective φ
        ⟨Function.LeftInverse.injective (fun x => congr_fun (congr_arg DFunLike.coe hleft) x),
         Function.RightInverse.surjective (fun y => congr_fun (congr_arg DFunLike.coe hright) y)⟩
    refine ⟨eM.trans eA, fun g => ?_⟩
    rw [RingEquiv.trans_apply]
    have h1 : eM (single (ContinuousMap.const (OMA.S_mo_67165.Delta 0) g) 1) = single g 1 := by
      simp [eM, eC, MonoidAlgebra.domCongr_single]
      rfl
    rw [h1]
    change φ (single g 1) = j g
    simp [φ, MonoidAlgebra.liftNCRingHom_single]

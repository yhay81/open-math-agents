import OMAStatements.S_mo_470917
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.GroupTheory.GroupAction.Defs

private def walkProd {V G : Type*} [Group G] {T : SimpleGraph V}
    (g : V → V → G) : ∀ {u v : V}, T.Walk u v → G
  | _, _, .nil => 1
  | u, _, .cons (v := w) _ p => g u w * walkProd g p

theorem OMA.solution : type_of% @OMA.S_mo_470917.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V T hT G _ g hcocyc
    classical
    obtain ⟨r⟩ := hT.connected.nonempty
    let pathTo : ∀ v : V, T.Walk v r := fun v => (hT.existsUnique_path v r).choose
    have hpath : ∀ v : V, (pathTo v).IsPath := fun v => (hT.existsUnique_path v r).choose_spec.1
    have huniq : ∀ {u v : V} (p q : T.Walk u v), p.IsPath → q.IsPath → p = q := by
      intro u v p q hp hq
      obtain ⟨p₀, _, hu⟩ := hT.existsUnique_path u v
      exact (hu p hp).trans (hu q hq).symm
    refine ⟨fun v => walkProd g (pathTo v), ?_⟩
    intro u v huv
    by_cases hu : u ∈ (pathTo v).support
    · have htake_path : ((pathTo v).takeUntil u hu).IsPath := (hpath v).takeUntil hu
      have hdrop_path : ((pathTo v).dropUntil u hu).IsPath := (hpath v).dropUntil hu
      have hedge_path : (SimpleGraph.Walk.cons huv.symm SimpleGraph.Walk.nil).IsPath := by
        simp [SimpleGraph.Walk.isPath_def, huv.ne']
      have htake_eq : (pathTo v).takeUntil u hu =
          SimpleGraph.Walk.cons huv.symm SimpleGraph.Walk.nil :=
        huniq _ _ htake_path hedge_path
      have hdrop_eq : (pathTo v).dropUntil u hu = pathTo u :=
        huniq _ _ hdrop_path (hpath u)
      have hv_eq : pathTo v = SimpleGraph.Walk.cons huv.symm (pathTo u) := by
        have hspec := SimpleGraph.Walk.take_spec (pathTo v) hu
        rw [htake_eq, hdrop_eq] at hspec
        simpa using hspec.symm
      have hprod : walkProd g (pathTo v) = (g u v)⁻¹ * walkProd g (pathTo u) := by
        rw [hv_eq]
        dsimp only [walkProd]
        rw [hcocyc u v huv]
      dsimp only
      rw [hprod, mul_inv_rev, inv_inv, mul_inv_cancel_left]
    · have hw_path : (SimpleGraph.Walk.cons huv (pathTo v)).IsPath :=
        (hpath v).cons hu
      have hu_eq : pathTo u = SimpleGraph.Walk.cons huv (pathTo v) :=
        huniq _ _ (hpath u) hw_path
      have hprod : walkProd g (pathTo u) = g u v * walkProd g (pathTo v) := by
        rw [hu_eq]
        rfl
      dsimp only
      rw [hprod, mul_inv_cancel_right]
  · intro G _ _ _ I g
    exact ⟨fun i => PathConnectedSpace.somePath (1 : G) (g i)⟩
  · intro B G P F _ _ _ π hπ_inv φ hφ_base hφ_equiv s
    let toFun : Quotient s → B × F :=
      Quotient.lift (fun pf : P × F => ((φ pf.1).1, (φ pf.1).2⁻¹ • pf.2)) (by
        rintro ⟨p₁, f₁⟩ ⟨p₂, f₂⟩ ⟨g, hp, hf⟩
        dsimp only at hp hf ⊢
        rw [← hp, ← hf, hφ_equiv g p₁]
        ext
        · rfl
        · dsimp only
          rw [mul_inv_rev, mul_smul, inv_smul_smul])
    let invFun : B × F → Quotient s :=
      fun bf => Quotient.mk s (φ.symm (bf.1, 1), bf.2)
    refine ⟨{
      toFun := toFun
      invFun := invFun
      left_inv := fun q => by
        induction q using Quotient.inductionOn with
        | _ pf =>
          rcases pf with ⟨p, f⟩
          apply Quotient.sound
          refine ⟨(φ p).2, ?_, ?_⟩
          · apply φ.injective
            rw [hφ_equiv, φ.apply_symm_apply, mul_one]
            exact Prod.ext rfl rfl
          · exact smul_inv_smul (φ p).2 f
      right_inv := fun ⟨b, f⟩ => by
        change ((φ (φ.symm (b, 1))).1, (φ (φ.symm (b, 1))).2⁻¹ • f) = (b, f)
        rw [φ.apply_symm_apply]
        simp
    }, ?_⟩
    intro p f
    exact hφ_base p

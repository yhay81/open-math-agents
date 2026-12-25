import OMAStatements.S_mo_250617
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_250617.main := by
  intro k hk1 _ n
  classical
  by_cases hn : n = 0
  · subst hn
    have hcyc_pos : ∀ π : Equiv.Perm (Fin k), 0 < OMA.S_mo_250617.cyc π := by
      intro π
      by_contra h0
      push Not at h0
      unfold OMA.S_mo_250617.cyc at h0
      have hc0 : Multiset.card π.cycleType = 0 := by omega
      have hfix0 : (Finset.univ.filter fun x => π x = x).card = 0 := by omega
      have h1 : π = 1 := Equiv.Perm.cycleType_eq_zero.mp (Multiset.card_eq_zero.mp hc0)
      subst h1
      have : (Finset.univ : Finset (Fin k)).card = 0 := by simpa using hfix0
      simp only [Finset.card_univ, Fintype.card_fin] at this
      omega
    have hsum0 : ∑ π : Equiv.Perm (Fin k), (0 : ℕ) ^ OMA.S_mo_250617.cyc π = 0 :=
      Finset.sum_eq_zero fun π _ => zero_pow (Nat.ne_of_gt (hcyc_pos π))
    rw [hsum0, Nat.choose_eq_zero_of_lt (by omega), mul_zero]
  · letI : MulAction (Equiv.Perm (Fin k)) (Fin k → Fin n) :=
      { smul := fun π f x => f (π⁻¹ x)
        one_smul := fun f => funext fun x => congrArg f (by simp)
        mul_smul := fun π σ f => funext fun x => by
          change f ((π * σ)⁻¹ x) = f (σ⁻¹ (π⁻¹ x))
          rw [mul_inv_rev]; rfl }
    have hfixed : ∀ π : Equiv.Perm (Fin k),
        Fintype.card (MulAction.fixedBy (Fin k → Fin n) π) = n ^ OMA.S_mo_250617.cyc π := by
      intro π
      let S : Setoid (Fin k) :=
        { r := fun x y => π.SameCycle x y
          iseqv := ⟨Equiv.Perm.SameCycle.refl π, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ }
      have heq : MulAction.fixedBy (Fin k → Fin n) π ≃ (Quotient S → Fin n) :=
        { toFun := fun f => Quotient.lift f.1 fun x y hxy => by
            obtain ⟨m, hm⟩ := hxy
            have hstep : ∀ z : Fin k, f.1 (π⁻¹ z) = f.1 z := fun z => congrFun f.2 z
            have hz : ∀ m : ℤ, ∀ z : Fin k, f.1 ((π ^ m) z) = f.1 z := by
              intro m
              induction m using Int.induction_on with
              | zero => intro z; simp
              | succ r ih =>
                intro z
                have hs : f.1 (π z) = f.1 z := by simpa using (hstep (π z)).symm
                rw [zpow_add_one, Equiv.Perm.mul_apply, ih (π z), hs]
              | pred r ih =>
                intro z
                rw [zpow_sub_one, Equiv.Perm.mul_apply, ih (π⁻¹ z), hstep z]
            rw [← hm, hz]
          invFun := fun g => ⟨fun x => g (Quotient.mk S x), funext fun x => by
            change g (Quotient.mk S (π⁻¹ x)) = g (Quotient.mk S x)
            congr 1; apply Quotient.sound
            exact ⟨1, by simp⟩⟩
          left_inv := fun _ => by ext x; rfl
          right_inv := fun _ => by ext q; refine Quotient.inductionOn q fun _ => rfl }
      rw [Fintype.card_congr heq, Fintype.card_fun, Fintype.card_fin]
      congr 1
      let isFixQ : Quotient S → Prop := fun q => ∃ x : Fin k, π x = x ∧ q = Quotient.mk S x
      have hfix_zpow : ∀ x : Fin k, π x = x → ∀ m : ℤ, (π ^ m) x = x := by
        intro x hfx m
        have hinv : π⁻¹ x = x := (Equiv.Perm.inv_eq_iff_eq.mpr hfx.symm)
        induction m using Int.induction_on with
        | zero => simp
        | succ r ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hfx, ih]
        | pred r ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, hinv, ih]
      have hqfix : Fintype.card {q : Quotient S // isFixQ q} =
          (Finset.univ.filter fun x : Fin k => π x = x).card := by
        rw [← Fintype.card_coe]
        symm
        refine Fintype.card_of_bijective
          (f := fun x : (Finset.univ.filter fun x : Fin k => π x = x) =>
            ⟨Quotient.mk S x.1, x.1, (Finset.mem_filter.mp x.2).2, rfl⟩) ⟨?_, ?_⟩
        · intro x y hxy
          obtain ⟨m, hm⟩ := Quotient.exact (congrArg Subtype.val hxy)
          exact Subtype.ext (by rw [← hm, hfix_zpow x.1 (Finset.mem_filter.mp x.2).2 m])
        · rintro ⟨q, x, hfx, rfl⟩
          exact ⟨⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx⟩⟩, rfl⟩
      have hqmove : Fintype.card {q : Quotient S // ¬ isFixQ q} = Multiset.card π.cycleType := by
        have hcf_card : π.cycleFactorsFinset.card = Multiset.card π.cycleType := by
          rw [Equiv.Perm.cycleType_def]; simp
        rw [← hcf_card, ← Fintype.card_coe]
        refine Fintype.card_of_bijective
          (f := fun q : {q : Quotient S // ¬ isFixQ q} =>
            ⟨Quotient.lift (fun x => π.cycleOf x) (fun _ _ hxy =>
              Equiv.Perm.SameCycle.cycleOf_eq hxy) q.1, by
              refine Quotient.inductionOn q.1 (fun x hx => ?_) q.2
              have hne : π x ≠ x := fun hfx => hx ⟨x, hfx, rfl⟩
              exact Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
                (Equiv.Perm.mem_support.mpr hne)⟩) ⟨?_, ?_⟩
        · rintro ⟨q1, hq1⟩ ⟨q2, hq2⟩ h12
          apply Subtype.ext
          have hval := congrArg Subtype.val h12
          dsimp only at hval ⊢
          refine Quotient.inductionOn₂ q1 q2 (fun x y hx hy hce => ?_) hq1 hq2 hval
          have hxn : π x ≠ x := fun hf => hx ⟨x, hf, rfl⟩
          have hmem : x ∈ (π.cycleOf x).support :=
            Equiv.Perm.mem_support.mpr (by rw [Equiv.Perm.cycleOf_apply_self]; exact hxn)
          rw [Quotient.lift_mk, Quotient.lift_mk] at hce
          rw [hce] at hmem
          have hsc : π.SameCycle y x :=
            (Equiv.Perm.mem_support_cycleOf_iff.mp hmem).1
          exact Quotient.sound hsc.symm
        · rintro ⟨c, hc⟩
          have hcyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
          have hne : ∃ x : Fin k, c x ≠ x := by
            by_contra h
            push Not at h
            exact hcyc.ne_one (Equiv.ext h)
          obtain ⟨x, hxne⟩ := hne
          have hx : x ∈ c.support := Equiv.Perm.mem_support.mpr hxne
          have hxn : π x ≠ x :=
            Equiv.Perm.mem_support.mp (Equiv.Perm.mem_cycleFactorsFinset_support_le hc hx)
          have hcf_eq : π.cycleOf x = c :=
            (Equiv.Perm.cycle_is_cycleOf hx hc).symm
          refine ⟨⟨Quotient.mk S x, ?_⟩, Subtype.ext hcf_eq⟩
          rintro ⟨y, hfy, hyq⟩
          obtain ⟨m, hm⟩ := Quotient.exact hyq
          have hxy : x = y := by
            have hsc : π.SameCycle y x := ⟨-m, by
              have : (π ^ m) x = y := hm
              rw [← this, ← Equiv.Perm.mul_apply, ← zpow_add]; simp⟩
            obtain ⟨r, hr⟩ := hsc
            rw [← hr, hfix_zpow y hfy r]
          exact hxn (by rw [hxy, hfy])
      have hsplit := Fintype.card_subtype_compl isFixQ
      have hle := Fintype.card_subtype_le isFixQ
      unfold OMA.S_mo_250617.cyc
      omega
    have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
      (Equiv.Perm (Fin k)) (Fin k → Fin n)
    have horb : Fintype.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin k)) (Fin k → Fin n)) =
        Nat.choose (n + k - 1) k := by
      let toSym : (Fin k → Fin n) → Sym (Fin n) k := fun f =>
        ⟨Multiset.map f Finset.univ.val, by simp⟩
      have hwd : ∀ f g : Fin k → Fin n,
          MulAction.orbitRel (Equiv.Perm (Fin k)) (Fin k → Fin n) f g → toSym f = toSym g := by
        rintro f g ⟨π, hπ⟩
        rw [← hπ]
        apply Subtype.ext
        change Multiset.map (g ∘ ⇑π⁻¹) Finset.univ.val = Multiset.map g Finset.univ.val
        rw [← Multiset.map_map]
        have hperm : Multiset.map (⇑π⁻¹) Finset.univ.val = Finset.univ.val := by
          have : Finset.univ.map π⁻¹.toEmbedding = (Finset.univ : Finset (Fin k)) := by
            ext x; simp
          exact congrArg Finset.val this
        rw [hperm]
      have heq : MulAction.orbitRel.Quotient (Equiv.Perm (Fin k)) (Fin k → Fin n) ≃ Sym (Fin n) k :=
        Equiv.ofBijective (Quotient.lift toSym hwd) ⟨?_, ?_⟩
      · rw [Fintype.card_congr heq, Sym.card_sym_eq_choose, Fintype.card_fin]
      · intro q1 q2 h12
        refine Quotient.inductionOn₂ q1 q2 (fun f g hfg => ?_) h12
        apply Quotient.sound
        have hm : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val :=
          congrArg Subtype.val hfg
        have hcount_eq : ∀ h : Fin k → Fin n, ∀ y : Fin n,
            (Multiset.map h Finset.univ.val).count y = (Finset.univ.filter fun x => h x = y).card := by
          intro h y
          rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map,
            Finset.card_def, Finset.filter_val]
          exact congrArg Multiset.card (Multiset.filter_congr fun x _ => eq_comm)
        have hfib : ∀ y : Fin n,
            Fintype.card {x : Fin k // f x = y} = Fintype.card {x : Fin k // g x = y} := by
          intro y
          have hc := congrArg (Multiset.count y) hm
          rw [hcount_eq f y, hcount_eq g y] at hc
          simpa [Fintype.card_subtype] using hc
        let eFib : ∀ y : Fin n, {x : Fin k // f x = y} ≃ {x : Fin k // g x = y} :=
          fun y => Fintype.equivOfCardEq (hfib y)
        let e1 : (Σ y : Fin n, {x : Fin k // f x = y}) ≃ Fin k := Equiv.sigmaFiberEquiv f
        let e2 : (Σ y : Fin n, {x : Fin k // g x = y}) ≃ Fin k := Equiv.sigmaFiberEquiv g
        let σ : Equiv.Perm (Fin k) := e1.symm.trans ((Equiv.sigmaCongrRight eFib).trans e2)
        refine ⟨σ⁻¹, funext fun x => ?_⟩
        change g ((σ⁻¹)⁻¹ x) = f x
        rw [inv_inv]
        exact (Equiv.sigmaCongrRight eFib (e1.symm x)).2.2
      · intro s
        have hlen : s.1.toList.length = k := by
          rw [Multiset.length_toList]; exact s.2
        let f : Fin k → Fin n := fun i => s.1.toList.get ⟨i.1, by omega⟩
        refine ⟨Quotient.mk _ f, ?_⟩
        apply Subtype.ext
        change Multiset.map f Finset.univ.val = s.1
        have hlist : List.ofFn f = s.1.toList := by
          apply List.ext_getElem
          · simp [hlen]
          · intro i h1 h2; simp [f]
        have hu : (Finset.univ : Finset (Fin k)).val = (List.finRange k : Multiset (Fin k)) := by
          simp [Fin.univ_def]
        rw [hu, Multiset.map_coe, ← List.ofFn_eq_map, hlist, Multiset.coe_toList]
    simp_rw [hfixed] at hburn
    rw [hburn, horb, Fintype.card_perm, Fintype.card_fin, mul_comm]

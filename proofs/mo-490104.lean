import OMAStatements.S_mo_490104
import Mathlib

open Topology ContinuousMap OMA.S_mo_490104

private lemma joined_eq_of_totallyDisconnected {X : Type} [TopologicalSpace X]
    [TotallyDisconnectedSpace X] {x y : X} (h : Joined x y) : x = y := by
  have hpc : IsPreconnected (Set.range h.somePath) :=
    isPreconnected_range h.somePath.continuous
  have hsub := TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (Set.subset_univ _) hpc
  exact hsub ⟨0, by simp⟩ ⟨1, by simp⟩

private lemma isOpen_pathComponent_cw {K : Type} [TopologicalSpace K] [T2Space K]
    [CWComplex (Set.univ : Set K)] (x : K) : IsOpen {y : K | Joined x y} := by
  let P : Set K := {y : K | Joined x y}
  rw [← isClosed_compl_iff]
  refine (CWComplex.closed (Set.univ : Set K) Pᶜ (Set.subset_univ _)).mpr fun n j => ?_
  have hpc : IsPathConnected (RelCWComplex.closedCell (C := (Set.univ : Set K)) (D := ∅) n j) := by
    change IsPathConnected (RelCWComplex.map (C := (Set.univ : Set K)) (D := ∅) n j ''
      Metric.closedBall 0 1)
    exact ((convex_closedBall (0 : Fin n → ℝ) 1).isPathConnected
      (Metric.nonempty_closedBall.mpr zero_le_one)).image'
      (RelCWComplex.continuousOn (C := (Set.univ : Set K)) (D := ∅) n j)
  by_cases hne : (P ∩ RelCWComplex.closedCell (C := (Set.univ : Set K)) (D := ∅) n j).Nonempty
  · rcases hne with ⟨z, hzP, hzC⟩
    have hsub : RelCWComplex.closedCell (C := (Set.univ : Set K)) (D := ∅) n j ⊆ P := by
      intro w hwC
      exact hzP.trans (hpc.joinedIn z hzC w hwC).joined
    have hemp : Pᶜ ∩ RelCWComplex.closedCell (C := (Set.univ : Set K)) (D := ∅) n j = ∅ := by
      ext w; constructor
      · rintro ⟨hw1, hw2⟩; exact hw1 (hsub hw2)
      · intro h; exact h.elim
    rw [hemp]
    exact isClosed_empty
  · have heq : Pᶜ ∩ RelCWComplex.closedCell (C := (Set.univ : Set K)) (D := ∅) n j =
        RelCWComplex.closedCell (C := (Set.univ : Set K)) (D := ∅) n j := by
      ext w; constructor
      · exact fun h => h.2
      · intro hw; exact ⟨fun hP => hne ⟨w, hP, hw⟩, hw⟩
    rw [heq]
    exact RelCWComplex.isClosed_closedCell

theorem OMA.solution : type_of% @OMA.S_mo_490104.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: D -> X totally disconnected non-discrete
    intro D X _ _ _ _ f hbij hndisc
    have hD_td : TotallyDisconnectedSpace D := inferInstance
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- pi0Map f bijective
      constructor
      · intro a b hab
        refine Quotient.inductionOn₂ a b (fun x y h => ?_) hab
        have h' : Joined (f x) (f y) := Quotient.exact h
        have hfx : f x = f y := joined_eq_of_totallyDisconnected h'
        have hx : x = y := hbij.1 hfx
        rw [hx]
      · intro b
        refine Quotient.inductionOn b fun y => ?_
        obtain ⟨x, rfl⟩ := hbij.2 y
        exact ⟨Quotient.mk _ x, rfl⟩
    · -- piMap f n d bijective
      intro n d
      have hgen_const : ∀ {Y : Type} [TopologicalSpace Y] [TotallyDisconnectedSpace Y]
          {y : Y} (g : GenLoop (Fin n) Y y) (t s : Fin n → unitInterval), g.1 t = g.1 s := by
        intro Y _ _ y g t s
        have hpc : IsPreconnected (Set.range g.1) := isPreconnected_range g.1.continuous
        have hsub := TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (Set.subset_univ _) hpc
        exact hsub ⟨t, rfl⟩ ⟨s, rfl⟩
      cases n with
      | zero =>
        let z0 : Fin 0 → unitInterval := fun i => i.elim0
        have hgen_val : ∀ {Y : Type} [TopologicalSpace Y] [TotallyDisconnectedSpace Y]
            {y : Y} (g₁ g₂ : GenLoop (Fin 0) Y y),
            HomotopyRel g₁.1 g₂.1 (Cube.boundary (Fin 0)) → g₁ = g₂ := by
          intro Y _ _ y g₁ g₂ H
          have hjoin : Joined (g₁.1 z0) (g₂.1 z0) :=
            ⟨{ toFun := fun s => H (s, z0)
               continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
               source' := by simp
               target' := by simp }⟩
          have heq : g₁.1 z0 = g₂.1 z0 := joined_eq_of_totallyDisconnected hjoin
          ext t
          have ht : t = z0 := funext fun i => i.elim0
          rw [ht]
          exact heq
        constructor
        · intro a b hab
          refine Quotient.inductionOn₂ a b (fun g₁ g₂ h => ?_) hab
          obtain ⟨H⟩ := Quotient.exact h
          have heq := hgen_val _ _ H
          have h1 : g₁ = g₂ := by
            ext t
            have ht := congrArg (fun k : GenLoop (Fin 0) X (f d) => k.1 t) heq
            exact hbij.1 ht
          rw [h1]
        · intro b
          refine Quotient.inductionOn b fun g => ?_
          obtain ⟨x, hx⟩ := hbij.2 (g.1 z0)
          let g' : GenLoop (Fin 0) D d :=
            ⟨ContinuousMap.const _ x, fun t ht => by
              rcases ht with ⟨i, _⟩; exact i.elim0⟩
          refine ⟨Quotient.mk _ g', ?_⟩
          apply Quotient.sound
          have : (⟨f.comp g'.1, fun t ht => congrArg f (g'.2 t ht)⟩ : GenLoop (Fin 0) X (f d)) = g := by
            ext t
            have ht : t = z0 := funext fun i => i.elim0
            rw [ht]
            exact hx
          change Nonempty (HomotopyRel (f.comp g'.1) g.1 (Cube.boundary (Fin 0)))
          rw [show f.comp g'.1 = g.1 from congrArg Subtype.val this]
          exact ⟨HomotopyRel.refl g.1 _⟩
      | succ m =>
        have hsub : ∀ {Y : Type} [TopologicalSpace Y] [TotallyDisconnectedSpace Y]
            {y : Y}, Subsingleton (π_ (m + 1) Y y) := by
          intro Y _ _ y
          constructor
          intro a b
          refine Quotient.inductionOn₂ a b fun g₁ g₂ => ?_
          have hg1 : g₁ = GenLoop.const := by
            ext t
            have h0 : (0 : Fin (m + 1) → unitInterval) ∈ Cube.boundary (Fin (m + 1)) :=
              ⟨0, Or.inl rfl⟩
            calc g₁.1 t = g₁.1 0 := hgen_const g₁ t 0
              _ = y := g₁.2 0 h0
          have hg2 : g₂ = GenLoop.const := by
            ext t
            have h0 : (0 : Fin (m + 1) → unitInterval) ∈ Cube.boundary (Fin (m + 1)) :=
              ⟨0, Or.inl rfl⟩
            calc g₂.1 t = g₂.1 0 := hgen_const g₂ t 0
              _ = y := g₂.2 0 h0
          rw [hg1, hg2]
        have := hsub (Y := D) (y := d)
        have := hsub (Y := X) (y := f d)
        exact ⟨fun _ _ _ => Subsingleton.elim _ _,
          fun b => ⟨Quotient.mk _ GenLoop.const, Subsingleton.elim _ _⟩⟩
    · -- ¬ ∃ e : D ≃ₕ X, e.toFun = f
      rintro ⟨e, he⟩
      have hleft : ∀ d : D, e.invFun (f d) = d := by
        intro d
        obtain ⟨H⟩ := e.left_inv
        have hj : Joined (e.invFun (e.toFun d)) d :=
          ⟨{ toFun := fun s => H (s, d)
             continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
             source' := by simp
             target' := by simp }⟩
        have := joined_eq_of_totallyDisconnected hj
        simpa [he] using this
      apply hndisc
      rw [discreteTopology_iff_isOpen_singleton]
      intro x
      obtain ⟨d, rfl⟩ := hbij.2 x
      have heq : e.invFun ⁻¹' {d} = {f d} := by
        ext y
        obtain ⟨d', rfl⟩ := hbij.2 y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, hleft d']
        exact ⟨fun h => by rw [h], fun h => hbij.1 h⟩
      rw [← heq]
      exact (isOpen_discrete {d}).preimage e.invFun.continuous
    · -- ¬ HasCWType X
      rintro ⟨K, _, _, _, ⟨e⟩⟩
      apply hndisc
      rw [discreteTopology_iff_isOpen_singleton]
      intro x
      let P : Set K := {y : K | Joined (e.toFun x) y}
      have hopen : IsOpen (e.toFun ⁻¹' P) := (isOpen_pathComponent_cw (e.toFun x)).preimage e.toFun.continuous
      have hpre : e.toFun ⁻¹' P = {x} := by
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, P, Set.mem_ofPred_eq]
        constructor
        · intro hj
          obtain ⟨H⟩ := e.left_inv
          let hx' : Joined (e.invFun (e.toFun x)) x :=
            ⟨{ toFun := fun s => H (s, x)
               continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
               source' := by simp
               target' := by simp }⟩
          have hx : Joined x (e.invFun (e.toFun x)) := hx'.symm
          have hy : Joined (e.invFun (e.toFun y)) y :=
            ⟨{ toFun := fun s => H (s, y)
               continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
               source' := by simp
               target' := by simp }⟩
          have hmid : Joined (e.invFun (e.toFun x)) (e.invFun (e.toFun y)) :=
            hj.map e.invFun.continuous
          exact (joined_eq_of_totallyDisconnected (hx.trans (hmid.trans hy))).symm
        · rintro rfl
          exact Joined.refl _
      rwa [hpre] at hopen
  · -- Part 2: Cantor space
    refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
    intro hdisc
    have hopen : IsOpen ({(fun _ : ℕ => false)} : Set (ℕ → Bool)) := isOpen_discrete _
    rw [isOpen_pi_iff] at hopen
    obtain ⟨I, u, hu, hsub⟩ := hopen (fun _ => false) rfl
    let n : ℕ := I.sup id + 1
    have hn : n ∉ I := fun h => by
      have : n ≤ I.sup id := Finset.le_sup (f := id) h
      omega
    let g : ℕ → Bool := fun k => if k = n then true else false
    have hg : g ∈ Set.pi (I : Set ℕ) u := by
      intro k hk
      have hne : k ≠ n := fun h => hn (h ▸ hk)
      simpa [g, hne] using (hu k hk).2
    have hgf : g = fun _ => false := hsub hg
    have := congrFun hgf n
    simp [g] at this
  · -- Part 3: counterexample for discrete fibrations
    let p : Fin 3 → Bool := fun i => i ≠ 0
    let h : Fin 3 → Fin 3 := fun i => if i = 0 then 0 else 1
    refine ⟨Fin 3, Fin 3, Bool, inferInstance, inferInstance, inferInstance, p, p, h, 0,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b; cases b
      · exact ⟨0, by simp [p]⟩
      · exact ⟨1, by simp [p]⟩
    · intro b; cases b
      · exact ⟨0, by simp [p]⟩
      · exact ⟨1, by simp [p]⟩
    · intro x; fin_cases x <;> simp [p, h]
    · refine ⟨?_, ?_, ?_⟩
      · intro x hx; fin_cases x <;> simp [p, h] at hx ⊢
      · intro x hx y hy _; fin_cases x <;> fin_cases y <;> simp [p] at hx hy ⊢
      · intro y hy; fin_cases y
        · exact ⟨0, by simp [p], by simp [h]⟩
        · simp [p, h] at hy
        · simp [p, h] at hy
    · intro hsurj
      obtain ⟨x, hx⟩ := hsurj 2
      fin_cases x <;> simp [h] at hx
    · intro hinj
      have : (1 : Fin 3) = 2 := hinj (by simp [h])
      omega
  · -- Part 4: all fibres
    intro E E' B B' p p' h b hp hcomm hbbij hfib
    constructor
    · intro x₁ x₂ hx
      have hbp : b (p x₁) = b (p x₂) := by rw [← hcomm x₁, ← hcomm x₂, hx]
      have hp' : p x₁ = p x₂ := hbbij.1 hbp
      exact (hfib x₁).2.1 (by rfl) hp'.symm hx
    · intro y
      obtain ⟨b₀, hb₀⟩ := hbbij.2 (p' y)
      obtain ⟨e, he⟩ := hp b₀
      have hpy : p' y = p' (h e) := by rw [hcomm e, he, hb₀]
      obtain ⟨x, _, hx⟩ := (hfib e).2.2 hpy
      exact ⟨x, hx⟩
  · -- Part 5: group homomorphisms
    intro E E' B B' _ _ _ _ p p' h b hp hcomm hbbij hfib
    constructor
    · intro x₁ x₂ hx
      have hbp : b (p (x₁ * x₂⁻¹)) = 1 := by
        rw [← hcomm, map_mul, map_inv, hx, mul_inv_cancel, map_one]
      have hp1 : p (x₁ * x₂⁻¹) = 1 := hbbij.1 (by rw [hbp, map_one])
      have hh1 : h (x₁ * x₂⁻¹) = 1 := by rw [map_mul, map_inv, hx, mul_inv_cancel]
      have heq : x₁ * x₂⁻¹ = 1 := hfib.2.1 hp1 (by simp) (by rw [hh1, map_one])
      exact eq_of_mul_inv_eq_one heq
    · intro y
      obtain ⟨b₀, hb₀⟩ := hbbij.2 (p' y)
      obtain ⟨e, he⟩ := hp b₀
      have hmem : p' ((h e)⁻¹ * y) = 1 := by
        rw [map_mul, map_inv, hcomm e, he, hb₀, inv_mul_cancel]
      obtain ⟨x, _, hx⟩ := hfib.2.2 hmem
      refine ⟨e * x, ?_⟩
      rw [map_mul, hx, mul_inv_cancel_left]

import OMAStatements.S_mo_179947
import Mathlib

open OMA.S_mo_179947

private theorem continuous_prod_quot {α γ : Type*} [TopologicalSpace α] [TopologicalSpace γ]
    (s : Setoid α) (f : unitInterval × Quotient s → γ)
    (hf : Continuous fun p : unitInterval × α => f (p.1, Quotient.mk s p.2)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, y₀⟩
  rw [ContinuousAt, Filter.tendsto_def]
  intro U hU
  rcases mem_nhds_iff.mp hU with ⟨W, hWU, hWopen, hmemW⟩
  let V : Set (unitInterval × α) := (fun p => f (p.1, Quotient.mk s p.2)) ⁻¹' W
  have hVopen : IsOpen V := hWopen.preimage hf
  have ht_cont : Continuous (fun t : unitInterval => f (t, y₀)) := by
    have hcomp : Continuous (fun t : unitInterval => f (t, Quotient.mk s y₀.out)) :=
      hf.comp (continuous_id.prodMk continuous_const)
    simpa [Quotient.out_eq] using hcomp
  have ht_nhds : (fun t : unitInterval => f (t, y₀)) ⁻¹' W ∈ nhds t₀ :=
    ht_cont.continuousAt.preimage_mem_nhds (hWopen.mem_nhds hmemW)
  rcases local_compact_nhds ht_nhds with ⟨K, hKnhds, hKsub, hKcomp⟩
  let S : Set (Quotient s) := { y | ∀ t ∈ K, f (t, y) ∈ W }
  have hSopen : IsOpen S := by
    rw [isOpen_coinduced, isOpen_iff_forall_mem_open]
    intro x hx
    have hsubV : K ×ˢ ({x} : Set α) ⊆ V := by
      rintro ⟨t, x'⟩ ⟨ht, hx'⟩
      simp only [Set.mem_singleton_iff] at hx'
      subst hx'
      exact hx t ht
    rcases generalized_tube_lemma hKcomp isCompact_singleton hVopen hsubV with
      ⟨A, B, _, hBopen, hKA, hxB, hAB⟩
    refine ⟨B, fun x' hx' t ht => ?_, hBopen, hxB (Set.mem_singleton x)⟩
    have hmem : (t, x') ∈ V := hAB ⟨hKA ht, hx'⟩
    exact hmem
  have hSmem : y₀ ∈ S := fun t ht => hKsub ht
  have hprod : K ×ˢ S ∈ nhds (t₀, y₀) := prod_mem_nhds hKnhds (hSopen.mem_nhds hSmem)
  exact Filter.mem_of_superset hprod (fun ⟨t, y⟩ ⟨ht, hy⟩ => hWU (hy t ht))

private theorem ptHomotopic_refl.{u} {X Y : PtSpace.{u}} (f : PtMap X Y) :
    PtHomotopic f f := by
  letI : TopologicalSpace X.carrier := X.top
  letI : TopologicalSpace Y.carrier := Y.top
  exact ⟨fun p => f.toFun p.2, f.cont.comp continuous_snd, fun _ => rfl, fun _ => rfl, fun _ => f.map_pt⟩

private theorem ptHomotopic_symm.{u} {X Y : PtSpace.{u}} {f g : PtMap X Y}
    (h : PtHomotopic f g) : PtHomotopic g f := by
  letI : TopologicalSpace X.carrier := X.top
  letI : TopologicalSpace Y.carrier := Y.top
  rcases h with ⟨H, cH, h0, h1, hpt⟩
  refine ⟨fun p => H (⟨1 - p.1.1, ⟨by linarith [p.1.2.2], by linarith [p.1.2.1]⟩⟩, p.2), ?_, ?_, ?_, ?_⟩
  · exact cH.comp ((Continuous.subtype_mk (continuous_const.sub (continuous_subtype_val.comp continuous_fst)) _).prodMk continuous_snd)
  · intro x
    have ht : (⟨1 - (0 : unitInterval).1, ⟨by norm_num, by norm_num⟩⟩ : unitInterval) = 1 := Subtype.ext (by norm_num)
    exact (congrArg (fun t => H (t, x)) ht).trans (h1 x)
  · intro x
    have ht : (⟨1 - (1 : unitInterval).1, ⟨by norm_num, by norm_num⟩⟩ : unitInterval) = 0 := Subtype.ext (by norm_num)
    exact (congrArg (fun t => H (t, x)) ht).trans (h0 x)
  · intro t; exact hpt _

private theorem ptHomotopic_trans.{u} {X Y : PtSpace.{u}} {f g h : PtMap X Y}
    (h1 : PtHomotopic f g) (h2 : PtHomotopic g h) : PtHomotopic f h := by
  letI : TopologicalSpace X.carrier := X.top
  letI : TopologicalSpace Y.carrier := Y.top
  rcases h1 with ⟨H1, c1, a1, b1, p1⟩
  rcases h2 with ⟨H2, c2, a2, b2, p2⟩
  let f1 (t : unitInterval) : unitInterval := ⟨min (2 * t.1) 1, ⟨le_min (by linarith [t.2.1]) zero_le_one, min_le_right _ _⟩⟩
  let f2 (t : unitInterval) : unitInterval := ⟨max (2 * t.1 - 1) 0, ⟨le_max_right _ _, max_le (by linarith [t.2.2]) zero_le_one⟩⟩
  let H : unitInterval × X.carrier → Y.carrier := fun p => if p.1.1 ≤ (1 / 2 : ℝ) then H1 (f1 p.1, p.2) else H2 (f2 p.1, p.2)
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_fst) continuous_const ?_
    · exact c1.comp ((Continuous.subtype_mk ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).min continuous_const) _).prodMk continuous_snd)
    · exact c2.comp ((Continuous.subtype_mk (((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const).max continuous_const) _).prodMk continuous_snd)
    · intro p hp
      have ht1 : f1 p.1 = 1 := Subtype.ext (by dsimp [f1]; rw [hp]; norm_num)
      have ht2 : f2 p.1 = 0 := Subtype.ext (by dsimp [f2]; rw [hp]; norm_num)
      rw [ht1, ht2, b1, a2]
  · intro x
    dsimp [H]; rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have ht : f1 0 = 0 := Subtype.ext (by dsimp [f1]; norm_num)
    rw [ht, a1]
  · intro x
    dsimp [H]; rw [if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]
    have ht : f2 1 = 1 := Subtype.ext (by dsimp [f2]; norm_num)
    rw [ht, b2]
  · intro t; dsimp [H]; split_ifs <;> [exact p1 _; exact p2 _]

private theorem ptHomotopic_comp_left.{u} {X Y Z : PtSpace.{u}} (k : PtMap Y Z)
    {f g : PtMap X Y} (h : PtHomotopic f g) : PtHomotopic (compPt k f) (compPt k g) := by
  letI : TopologicalSpace X.carrier := X.top
  letI : TopologicalSpace Y.carrier := Y.top
  letI : TopologicalSpace Z.carrier := Z.top
  rcases h with ⟨H, cH, h0, h1, hpt⟩
  exact ⟨fun p => k.toFun (H p), k.cont.comp cH,
    fun x => congrArg k.toFun (h0 x), fun x => congrArg k.toFun (h1 x),
    fun t => (congrArg k.toFun (hpt t)).trans k.map_pt⟩

private theorem ptHomotopic_comp_right.{u} {X Y Z : PtSpace.{u}} {f g : PtMap Y Z}
    (h : PtHomotopic f g) (k : PtMap X Y) : PtHomotopic (compPt f k) (compPt g k) := by
  letI : TopologicalSpace X.carrier := X.top
  letI : TopologicalSpace Y.carrier := Y.top
  letI : TopologicalSpace Z.carrier := Z.top
  rcases h with ⟨H, cH, h0, h1, hpt⟩
  exact ⟨fun p => H (p.1, k.toFun p.2),
    cH.comp (continuous_fst.prodMk (k.cont.comp continuous_snd)),
    fun x => h0 (k.toFun x), fun x => h1 (k.toFun x),
    fun t => by dsimp only; rw [k.map_pt]; exact hpt t⟩

private theorem ptHomotopic_wedgeLift.{u} {X Y Z : PtSpace.{u}}
    {f₁ f₂ : PtMap X Z} {g₁ g₂ : PtMap Y Z}
    (hf : PtHomotopic f₁ f₂) (hg : PtHomotopic g₁ g₂) :
    PtHomotopic (wedgeLift f₁ g₁) (wedgeLift f₂ g₂) := by
  letI : TopologicalSpace X.carrier := X.top
  letI : TopologicalSpace Y.carrier := Y.top
  letI : TopologicalSpace Z.carrier := Z.top
  letI : TopologicalSpace (wedge X Y).carrier := (wedge X Y).top
  rcases hf with ⟨Hf, cHf, hf0, hf1, hfpt⟩
  rcases hg with ⟨Hg, cHg, hg0, hg1, hgpt⟩
  let Hraw : unitInterval × (X.carrier ⊕ Y.carrier) → Z.carrier := fun p =>
    match p.2 with
    | Sum.inl x => Hf (p.1, x)
    | Sum.inr y => Hg (p.1, y)
  have hHraw_cont : Continuous Hraw := by
    let e : unitInterval × (X.carrier ⊕ Y.carrier) ≃ₜ (unitInterval × X.carrier) ⊕ (unitInterval × Y.carrier) :=
      Homeomorph.prodSumDistrib
    have hcomp : Continuous ((Sum.elim Hf Hg) ∘ e) := (cHf.sumElim cHg).comp e.continuous
    convert hcomp using 1
    funext ⟨t, s⟩; cases s <;> rfl
  have hresp : ∀ (t : unitInterval) (a b : X.carrier ⊕ Y.carrier),
      (wedgeSetoid X Y).r a b → Hraw (t, a) = Hraw (t, b) := by
    intro t a b hrel
    rcases hrel with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (hfpt t).trans (hgpt t).symm
    · exact (hgpt t).trans (hfpt t).symm
  let H : unitInterval × (wedge X Y).carrier → Z.carrier :=
    fun p => Hraw (p.1, (p.2).out)
  have hH_eq : ∀ (t : unitInterval) (s : X.carrier ⊕ Y.carrier),
      H (t, Quotient.mk (wedgeSetoid X Y) s) = Hraw (t, s) := fun t s =>
    hresp t _ _ (Quotient.exact (Quotient.out_eq (Quotient.mk (wedgeSetoid X Y) s)))
  have hH_cont : Continuous H :=
    continuous_prod_quot (wedgeSetoid X Y) H (by
      convert hHraw_cont using 1
      funext ⟨t, s⟩; exact hH_eq t s)
  refine ⟨H, hH_cont, ?_, ?_, ?_⟩
  · intro q; induction q using Quotient.inductionOn with | h s =>
    refine (hH_eq 0 s).trans ?_
    cases s with
    | inl x => exact hf0 x
    | inr y => exact hg0 y
  · intro q; induction q using Quotient.inductionOn with | h s =>
    refine (hH_eq 1 s).trans ?_
    cases s with
    | inl x => exact hf1 x
    | inr y => exact hg1 y
  · intro t
    exact (hH_eq t (Sum.inl X.pt)).trans (hfpt t)

theorem OMA.solution : type_of% @OMA.S_mo_179947.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y Z
    have hmk : ∀ (p q : PtMap (wedge X Y) Z), p.toFun = q.toFun → p = q := by
      rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl; rfl
    exact ⟨{
      toFun := fun f => (compPt f (wedgeInl X Y), compPt f (wedgeInr X Y))
      invFun := fun fg => wedgeLift fg.1 fg.2
      left_inv := fun f => hmk _ _ (funext fun q => by
        induction q using Quotient.inductionOn with | h s => cases s <;> rfl)
      right_inv := fun ⟨f, g⟩ => by
        apply Prod.ext
        · rcases f with ⟨_, _, _⟩; rfl
        · rcases g with ⟨_, _, _⟩; rfl }⟩
  · intro X
    letI : TopologicalSpace X.carrier := X.top
    letI : TopologicalSpace (redSusp X).carrier := (redSusp X).top
    letI : TopologicalSpace (wedge (redSusp X) (redSusp X)).carrier := (wedge (redSusp X) (redSusp X)).top
    let f1 (t : unitInterval) : unitInterval := ⟨min (2 * t.1) 1, ⟨le_min (by linarith [t.2.1]) zero_le_one, min_le_right _ _⟩⟩
    let f2 (t : unitInterval) : unitInterval := ⟨max (2 * t.1 - 1) 0, ⟨le_max_right _ _, max_le (by linarith [t.2.2]) zero_le_one⟩⟩
    let pinchRaw : unitInterval × X.carrier → (wedge (redSusp X) (redSusp X)).carrier := fun p =>
      if p.1.1 ≤ (1 / 2 : ℝ) then
        (wedgeInl (redSusp X) (redSusp X)).toFun (Quotient.mk (suspSetoid X) (f1 p.1, p.2))
      else
        (wedgeInr (redSusp X) (redSusp X)).toFun (Quotient.mk (suspSetoid X) (f2 p.1, p.2))
    have hc_pinchRaw : Continuous pinchRaw := by
      refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_fst) continuous_const ?_
      · exact (wedgeInl _ _).cont.comp (continuous_quotient_mk'.comp
          ((Continuous.subtype_mk ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).min continuous_const) _).prodMk continuous_snd))
      · exact (wedgeInr _ _).cont.comp (continuous_quotient_mk'.comp
          ((Continuous.subtype_mk (((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const).max continuous_const) _).prodMk continuous_snd))
      · intro p hp
        have ht1 : f1 p.1 = 1 := Subtype.ext (by dsimp [f1]; rw [hp]; norm_num)
        have ht2 : f2 p.1 = 0 := Subtype.ext (by dsimp [f2]; rw [hp]; norm_num)
        rw [ht1, ht2]
        have hL : Quotient.mk (suspSetoid X) (1, p.2) = (redSusp X).pt :=
          Quotient.sound (Or.inr ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩)
        have hR : Quotient.mk (suspSetoid X) (0, p.2) = (redSusp X).pt :=
          Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)
        rw [hL, hR, (wedgeInl _ _).map_pt, (wedgeInr _ _).map_pt]
    have hbase_pinch : ∀ p : unitInterval × X.carrier, isSuspBase X p → pinchRaw p = (wedge (redSusp X) (redSusp X)).pt := by
      rintro ⟨t, x⟩ (rfl | rfl | rfl)
      · dsimp [pinchRaw]; rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have ht : f1 0 = 0 := Subtype.ext (by dsimp [f1]; norm_num)
        rw [ht]
        have : Quotient.mk (suspSetoid X) (0, x) = (redSusp X).pt :=
          Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)
        rw [this]; exact (wedgeInl _ _).map_pt
      · dsimp [pinchRaw]; rw [if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]
        have ht : f2 1 = 1 := Subtype.ext (by dsimp [f2]; norm_num)
        rw [ht]
        have : Quotient.mk (suspSetoid X) (1, x) = (redSusp X).pt :=
          Quotient.sound (Or.inr ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩)
        rw [this]; exact (wedgeInr _ _).map_pt
      · dsimp [pinchRaw]; split_ifs
        · have : Quotient.mk (suspSetoid X) (f1 t, X.pt) = (redSusp X).pt :=
            Quotient.sound (Or.inr ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩)
          rw [this]; exact (wedgeInl _ _).map_pt
        · have : Quotient.mk (suspSetoid X) (f2 t, X.pt) = (redSusp X).pt :=
            Quotient.sound (Or.inr ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩)
          rw [this]; exact (wedgeInr _ _).map_pt
    let pinch : PtMap (redSusp X) (wedge (redSusp X) (redSusp X)) := {
      toFun := Quotient.lift pinchRaw (by
        rintro p q (rfl | ⟨h1, h2⟩)
        · rfl
        · exact (hbase_pinch p h1).trans (hbase_pinch q h2).symm)
      cont := continuous_quot_lift _ hc_pinchRaw
      map_pt := hbase_pinch (0, X.pt) (Or.inl rfl) }
    refine ⟨pinch, ?_, ?_⟩
    · let reparamL (s t : unitInterval) : unitInterval :=
        ⟨(1 - s.1) * (f1 t).1 + s.1 * t.1,
         ⟨by nlinarith [s.2.1, s.2.2, (f1 t).2.1, t.2.1],
          by nlinarith [s.2.1, s.2.2, (f1 t).2.2, t.2.2]⟩⟩
      let Hraw : unitInterval × (unitInterval × X.carrier) → (redSusp X).carrier :=
        fun p => Quotient.mk (suspSetoid X) (reparamL p.1 p.2.1, p.2.2)
      have hcHraw : Continuous Hraw :=
        continuous_quotient_mk'.comp
          ((Continuous.subtype_mk
            (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
              ((continuous_const.mul (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).min continuous_const)).add
              ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))) _).prodMk
            (continuous_snd.comp continuous_snd))
      have hHbase : ∀ (s : unitInterval) (q : unitInterval × X.carrier), isSuspBase X q → Hraw (s, q) = (redSusp X).pt := by
        rintro s ⟨t, x⟩ (rfl | rfl | rfl)
        · have ht : reparamL s 0 = 0 := Subtype.ext (by dsimp [reparamL, f1]; norm_num)
          exact Quotient.sound (Or.inr ⟨Or.inl ht, Or.inl rfl⟩)
        · have ht : reparamL s 1 = 1 := Subtype.ext (by dsimp [reparamL, f1]; norm_num)
          exact Quotient.sound (Or.inr ⟨Or.inr (Or.inl ht), Or.inl rfl⟩)
        · exact Quotient.sound (Or.inr ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩)
      let H : unitInterval × (redSusp X).carrier → (redSusp X).carrier := fun p => Hraw (p.1, p.2.out)
      have hHeq : ∀ (s : unitInterval) (q : unitInterval × X.carrier), H (s, Quotient.mk (suspSetoid X) q) = Hraw (s, q) := by
        intro s q
        have hrel := Quotient.exact (Quotient.out_eq (Quotient.mk (suspSetoid X) q))
        rcases hrel with heq | ⟨h1, h2⟩
        · exact congrArg (fun r => Hraw (s, r)) heq
        · exact (hHbase s _ h1).trans (hHbase s q h2).symm
      refine ⟨H, continuous_prod_quot (suspSetoid X) H (by
        convert hcHraw using 1; funext ⟨s, q⟩; exact hHeq s q),
        ?_, ?_, ?_⟩
      · intro w; induction w using Quotient.inductionOn with | h q =>
        rw [hHeq 0 q]
        have ht : reparamL 0 q.1 = f1 q.1 := Subtype.ext (by dsimp [reparamL]; norm_num)
        dsimp [Hraw]; rw [ht]
        change Quotient.mk (suspSetoid X) (f1 q.1, q.2) = (wedgeProjL (redSusp X) (redSusp X)).toFun (pinchRaw q)
        dsimp [pinchRaw]
        by_cases hle : q.1.1 ≤ (1 / 2 : ℝ)
        · rw [if_pos hle]; rfl
        · rw [if_neg hle]
          change Quotient.mk (suspSetoid X) (f1 q.1, q.2) = (redSusp X).pt
          have ht1 : f1 q.1 = 1 := Subtype.ext (by dsimp [f1]; exact min_eq_right (by linarith))
          rw [ht1]; exact Quotient.sound (Or.inr ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩)
      · intro w; induction w using Quotient.inductionOn with | h q =>
        rw [hHeq 1 q]
        have ht : reparamL 1 q.1 = q.1 := Subtype.ext (by dsimp [reparamL]; norm_num)
        dsimp [Hraw]; rw [ht]; rfl
      · intro s; exact (hHeq s (0, X.pt)).trans (hHbase s (0, X.pt) (Or.inl rfl))
    · let reparamR (s t : unitInterval) : unitInterval :=
        ⟨(1 - s.1) * (f2 t).1 + s.1 * t.1,
         ⟨by nlinarith [s.2.1, s.2.2, (f2 t).2.1, t.2.1],
          by nlinarith [s.2.1, s.2.2, (f2 t).2.2, t.2.2]⟩⟩
      let Hraw : unitInterval × (unitInterval × X.carrier) → (redSusp X).carrier :=
        fun p => Quotient.mk (suspSetoid X) (reparamR p.1 p.2.1, p.2.2)
      have hcHraw : Continuous Hraw :=
        continuous_quotient_mk'.comp
          ((Continuous.subtype_mk
            (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
              (((continuous_const.mul (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).sub continuous_const).max continuous_const)).add
              ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))) _).prodMk
            (continuous_snd.comp continuous_snd))
      have hHbase : ∀ (s : unitInterval) (q : unitInterval × X.carrier), isSuspBase X q → Hraw (s, q) = (redSusp X).pt := by
        rintro s ⟨t, x⟩ (rfl | rfl | rfl)
        · have ht : reparamR s 0 = 0 := Subtype.ext (by dsimp [reparamR, f2]; norm_num)
          exact Quotient.sound (Or.inr ⟨Or.inl ht, Or.inl rfl⟩)
        · have ht : reparamR s 1 = 1 := Subtype.ext (by dsimp [reparamR, f2]; norm_num)
          exact Quotient.sound (Or.inr ⟨Or.inr (Or.inl ht), Or.inl rfl⟩)
        · exact Quotient.sound (Or.inr ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩)
      let H : unitInterval × (redSusp X).carrier → (redSusp X).carrier := fun p => Hraw (p.1, p.2.out)
      have hHeq : ∀ (s : unitInterval) (q : unitInterval × X.carrier), H (s, Quotient.mk (suspSetoid X) q) = Hraw (s, q) := by
        intro s q
        have hrel := Quotient.exact (Quotient.out_eq (Quotient.mk (suspSetoid X) q))
        rcases hrel with heq | ⟨h1, h2⟩
        · exact congrArg (fun r => Hraw (s, r)) heq
        · exact (hHbase s _ h1).trans (hHbase s q h2).symm
      refine ⟨H, continuous_prod_quot (suspSetoid X) H (by
        convert hcHraw using 1; funext ⟨s, q⟩; exact hHeq s q),
        ?_, ?_, ?_⟩
      · intro w; induction w using Quotient.inductionOn with | h q =>
        rw [hHeq 0 q]
        have ht : reparamR 0 q.1 = f2 q.1 := Subtype.ext (by dsimp [reparamR]; norm_num)
        dsimp [Hraw]; rw [ht]
        change Quotient.mk (suspSetoid X) (f2 q.1, q.2) = (wedgeProjR (redSusp X) (redSusp X)).toFun (pinchRaw q)
        dsimp [pinchRaw]
        by_cases hle : q.1.1 ≤ (1 / 2 : ℝ)
        · rw [if_pos hle]
          change Quotient.mk (suspSetoid X) (f2 q.1, q.2) = (redSusp X).pt
          have ht0 : f2 q.1 = 0 := Subtype.ext (by dsimp [f2]; exact max_eq_right (by linarith))
          rw [ht0]; exact Quotient.sound (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)
        · rw [if_neg hle]; rfl
      · intro w; induction w using Quotient.inductionOn with | h q =>
        rw [hHeq 1 q]
        have ht : reparamR 1 q.1 = q.1 := Subtype.ext (by dsimp [reparamR]; norm_num)
        dsimp [Hraw]; rw [ht]; rfl
      · intro s; exact (hHeq s (0, X.pt)).trans (hHbase s (0, X.pt) (Or.inl rfl))
  · rintro X Y ⟨μX, hXL, hXR⟩ ⟨μY, hYL, hYR⟩
    let W := wedge X Y
    let incLX : PtMap (wedge X X) (wedge W W) :=
      wedgeLift (compPt (wedgeInl W W) (wedgeInl X Y)) (compPt (wedgeInr W W) (wedgeInl X Y))
    let incRY : PtMap (wedge Y Y) (wedge W W) :=
      wedgeLift (compPt (wedgeInl W W) (wedgeInr X Y)) (compPt (wedgeInr W W) (wedgeInr X Y))
    let μW : PtMap W (wedge W W) := wedgeLift (compPt incLX μX) (compPt incRY μY)
    refine ⟨μW, ?_, ?_⟩
    · have hL : compPt (wedgeProjL W W) μW = wedgeLift (compPt (wedgeInl X Y) (compPt (wedgeProjL X X) μX))
          (compPt (wedgeInr X Y) (compPt (wedgeProjL Y Y) μY)) := by
        have hmk : ∀ (p q : PtMap W W), p.toFun = q.toFun → p = q := by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl; rfl
        apply hmk; funext q; induction q using Quotient.inductionOn with | h s =>
        cases s with
        | inl x =>
          change (wedgeProjL W W).toFun (incLX.toFun (μX.toFun x)) = (wedgeInl X Y).toFun ((wedgeProjL X X).toFun (μX.toFun x))
          induction μX.toFun x using Quotient.inductionOn with | h t =>
          cases t <;> rfl
        | inr y =>
          change (wedgeProjL W W).toFun (incRY.toFun (μY.toFun y)) = (wedgeInr X Y).toFun ((wedgeProjL Y Y).toFun (μY.toFun y))
          induction μY.toFun y using Quotient.inductionOn with | h t =>
          cases t with
          | inl _ => rfl
          | inr _ => exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have hid : idPt W = wedgeLift (wedgeInl X Y) (wedgeInr X Y) := by
        have hmk : ∀ (p q : PtMap W W), p.toFun = q.toFun → p = q := by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl; rfl
        apply hmk; funext q; induction q using Quotient.inductionOn with | h s => cases s <;> rfl
      rw [hL, hid]
      exact ptHomotopic_wedgeLift (ptHomotopic_comp_left (wedgeInl X Y) hXL) (ptHomotopic_comp_left (wedgeInr X Y) hYL)
    · have hR : compPt (wedgeProjR W W) μW = wedgeLift (compPt (wedgeInl X Y) (compPt (wedgeProjR X X) μX))
          (compPt (wedgeInr X Y) (compPt (wedgeProjR Y Y) μY)) := by
        have hmk : ∀ (p q : PtMap W W), p.toFun = q.toFun → p = q := by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl; rfl
        apply hmk; funext q; induction q using Quotient.inductionOn with | h s =>
        cases s with
        | inl x =>
          change (wedgeProjR W W).toFun (incLX.toFun (μX.toFun x)) = (wedgeInl X Y).toFun ((wedgeProjR X X).toFun (μX.toFun x))
          induction μX.toFun x using Quotient.inductionOn with | h t =>
          cases t <;> rfl
        | inr y =>
          change (wedgeProjR W W).toFun (incRY.toFun (μY.toFun y)) = (wedgeInr X Y).toFun ((wedgeProjR Y Y).toFun (μY.toFun y))
          induction μY.toFun y using Quotient.inductionOn with | h t =>
          cases t with
          | inl _ => exact Quotient.sound (Or.inr (Or.inl ⟨rfl, rfl⟩))
          | inr _ => rfl
      have hid : idPt W = wedgeLift (wedgeInl X Y) (wedgeInr X Y) := by
        have hmk : ∀ (p q : PtMap W W), p.toFun = q.toFun → p = q := by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl; rfl
        apply hmk; funext q; induction q using Quotient.inductionOn with | h s => cases s <;> rfl
      rw [hR, hid]
      exact ptHomotopic_wedgeLift (ptHomotopic_comp_left (wedgeInl X Y) hXR) (ptHomotopic_comp_left (wedgeInr X Y) hYR)
  · rintro X Y ⟨f, g, _, hfg⟩ ⟨μX, hXL, hXR⟩
    let ff : PtMap (wedge X X) (wedge Y Y) :=
      wedgeLift (compPt (wedgeInl Y Y) f) (compPt (wedgeInr Y Y) f)
    let μY : PtMap Y (wedge Y Y) := compPt ff (compPt μX g)
    refine ⟨μY, ?_, ?_⟩
    · have h1 : compPt (wedgeProjL Y Y) μY = compPt f (compPt (compPt (wedgeProjL X X) μX) g) := by
        have hmk : ∀ (p q : PtMap Y Y), p.toFun = q.toFun → p = q := by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl; rfl
        apply hmk; funext y
        change (wedgeProjL Y Y).toFun (ff.toFun (μX.toFun (g.toFun y))) = f.toFun ((wedgeProjL X X).toFun (μX.toFun (g.toFun y)))
        induction μX.toFun (g.toFun y) using Quotient.inductionOn with | h s =>
        cases s with
        | inl x => rfl
        | inr x => exact f.map_pt.symm
      rw [h1]
      exact ptHomotopic_trans
        (ptHomotopic_comp_left f (ptHomotopic_comp_right hXL g))
        hfg
    · have h1 : compPt (wedgeProjR Y Y) μY = compPt f (compPt (compPt (wedgeProjR X X) μX) g) := by
        have hmk : ∀ (p q : PtMap Y Y), p.toFun = q.toFun → p = q := by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl; rfl
        apply hmk; funext y
        change (wedgeProjR Y Y).toFun (ff.toFun (μX.toFun (g.toFun y))) = f.toFun ((wedgeProjR X X).toFun (μX.toFun (g.toFun y)))
        induction μX.toFun (g.toFun y) using Quotient.inductionOn with | h s =>
        cases s with
        | inl x => exact f.map_pt.symm
        | inr x => rfl
      rw [h1]
      exact ptHomotopic_trans
        (ptHomotopic_comp_left f (ptHomotopic_comp_right hXR g))
        hfg

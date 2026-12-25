import OMAStatements.S_mo_458622
import Mathlib

open OMA.S_mo_458622 CategoryTheory Simplicial Opposite

private lemma oneEdge_const_map {X : SSet.{0}} (hX : OneEdge X)
    {F : Sh X} {a : SimplexCategoryᵒᵖ} (z : F.obj.left.obj a)
    (α β : a ⟶ op ⦋0⦌) :
    F.obj.left.map α z = F.obj.left.map β z := by
  obtain ⟨⟨v, hv⟩, ⟨e, he⟩⟩ := hX
  let i : ℕ := α.unop.toOrderHom 0
  let j : ℕ := β.unop.toOrderHom 0
  have hle : ∀ (u w : Fin (a.unop.len + 1)), u ≤ w →
      ∀ (μ ν : a ⟶ op ⦋0⦌), μ.unop.toOrderHom 0 = u → ν.unop.toOrderHom 0 = w →
        F.obj.left.map μ z = F.obj.left.map ν z := by
    intro u w huw μ ν hμ hν
    let γ : ⦋1⦌ ⟶ a.unop := SimplexCategory.Hom.mk ⟨fun t => if t = 0 then u else w, by
      intro x y hxy
      fin_cases x <;> fin_cases y
      · exact le_rfl
      · simpa using huw
      · have : (1 : Fin 2) ≤ 0 := hxy; simp at this
      · exact le_rfl⟩
    let δ₀ : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ (n := 0) 0
    let δ₁ : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ (n := 0) 1
    let σ : ⦋1⦌ ⟶ ⦋0⦌ := SimplexCategory.σ (n := 0) 0
    have hμ_eq : γ.op ≫ δ₁.op = μ := by
      apply Quiver.Hom.unop_inj
      ext t; fin_cases t
      change (γ.toOrderHom (δ₁.toOrderHom 0)).1 = (μ.unop.toOrderHom 0).1
      rw [hμ]; rfl
    have hν_eq : γ.op ≫ δ₀.op = ν := by
      apply Quiver.Hom.unop_inj
      ext t; fin_cases t
      change (γ.toOrderHom (δ₀.toOrderHom 0)).1 = (ν.unop.toOrderHom 0).1
      rw [hν]; rfl
    have hσ0 : σ.op ≫ δ₀.op = 𝟙 (op ⦋0⦌) := by
      apply Quiver.Hom.unop_inj; ext t; fin_cases t; rfl
    have hσ1 : σ.op ≫ δ₁.op = 𝟙 (op ⦋0⦌) := by
      apply Quiver.Hom.unop_inj; ext t; fin_cases t; rfl
    let y : F.obj.left.obj (op ⦋1⦌) := F.obj.left.map γ.op z
    let s₀ : F.obj.left.obj (op ⦋0⦌) := F.obj.left.map δ₀.op y
    let y' : F.obj.left.obj (op ⦋1⦌) := F.obj.left.map σ.op s₀
    have hy_hom : F.obj.hom.app (op ⦋1⦌) y = e := he _
    have hy'_hom : F.obj.hom.app (op ⦋1⦌) y' = e := he _
    have hy0 : F.obj.left.map δ₀.op y = s₀ := rfl
    have hy'0 : F.obj.left.map δ₀.op y' = s₀ := by
      change (F.obj.left.map σ.op ≫ F.obj.left.map δ₀.op) s₀ = s₀
      rw [← F.obj.left.map_comp, hσ0, F.obj.left.map_id]; rfl
    have hy_eq : y' = y := by
      have huniq := F.property (op ⦋1⦌) (op ⦋0⦌) δ₀.op e s₀ (by
        have hn := congrArg (fun k => k y) (F.obj.hom.naturality δ₀.op)
        simp only [types_comp_apply, hy_hom, s₀] at hn ⊢
        exact hn)
      have h1 : y = huniq.choose := huniq.choose_spec.2 y ⟨hy_hom, hy0⟩
      have h2 : y' = huniq.choose := huniq.choose_spec.2 y' ⟨hy'_hom, hy'0⟩
      rw [h2, h1]
    have h10 : F.obj.left.map δ₁.op y = F.obj.left.map δ₀.op y := by
      rw [← hy_eq, hy'0]
      change (F.obj.left.map σ.op ≫ F.obj.left.map δ₁.op) s₀ = s₀
      rw [← F.obj.left.map_comp, hσ1, F.obj.left.map_id]; rfl
    rw [← hμ_eq, ← hν_eq, F.obj.left.map_comp, F.obj.left.map_comp]
    exact h10
  rcases le_total (α.unop.toOrderHom 0) (β.unop.toOrderHom 0) with h | h
  · exact hle _ _ h α β rfl rfl
  · exact (hle _ _ h β α rfl rfl).symm

private lemma constSheaf_isEquivalence (X : SSet.{0}) (hX : OneEdge X) :
    (constSheaf X).IsEquivalence := by
  obtain ⟨⟨v, hv⟩, ⟨e, he⟩⟩ := hX
  have hX' : OneEdge X := ⟨⟨v, hv⟩, ⟨e, he⟩⟩
  let ι : ∀ a : SimplexCategoryᵒᵖ, a ⟶ op ⦋0⦌ := fun a =>
    Quiver.Hom.op (SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ : ⦋0⦌ ⟶ a.unop)
  let eval0 : Sh X ⥤ Type :=
    { obj := fun F => F.obj.left.obj (op ⦋0⦌)
      map := fun f => f.hom.left.app (op ⦋0⦌) }
  have huniq : ∀ (F : Sh X) (a : SimplexCategoryᵒᵖ) (x : X.obj a) (s : F.obj.left.obj (op ⦋0⦌)),
      ∃! z : F.obj.left.obj a, F.obj.hom.app a z = x ∧ F.obj.left.map (ι a) z = s := fun F a x s =>
    F.property a (op ⦋0⦌) (ι a) x s (by rw [hv (F.obj.hom.app (op ⦋0⦌) s), hv (X.map (ι a) x)])
  let fwd : ∀ (F : Sh X) (a : SimplexCategoryᵒᵖ),
      F.obj.left.obj (op ⦋0⦌) × X.obj a → F.obj.left.obj a := fun F a p =>
    (huniq F a p.2 p.1).choose
  have hfwd_spec : ∀ (F : Sh X) (a : SimplexCategoryᵒᵖ) (p : F.obj.left.obj (op ⦋0⦌) × X.obj a),
      F.obj.hom.app a (fwd F a p) = p.2 ∧ F.obj.left.map (ι a) (fwd F a p) = p.1 := fun F a p =>
    (huniq F a p.2 p.1).choose_spec.1
  have hfwd_eq : ∀ (F : Sh X) (a : SimplexCategoryᵒᵖ) (z : F.obj.left.obj a),
      fwd F a (F.obj.left.map (ι a) z, F.obj.hom.app a z) = z := fun F a z =>
    ((huniq F a (F.obj.hom.app a z) (F.obj.left.map (ι a) z)).choose_spec.2 z ⟨rfl, rfl⟩).symm
  let unitIso : 𝟭 Type ≅ constSheaf X ⋙ eval0 :=
    NatIso.ofComponents
      (fun S =>
        { hom := ↾fun s => (s, v)
          inv := ↾fun p => p.1
          hom_inv_id := rfl
          inv_hom_id := by ext ⟨s, w⟩; exact Prod.ext rfl (hv w).symm })
      (fun _ => rfl)
  let counitIso : eval0 ⋙ constSheaf X ≅ 𝟭 (Sh X) :=
    NatIso.ofComponents
      (fun F =>
        { hom := InducedCategory.homMk <| Over.homMk
            { app := fun a => ↾fwd F a
              naturality := fun a b α => by
                ext ⟨s, x⟩
                change fwd F b (s, X.map α x) = F.obj.left.map α (fwd F a (s, x))
                have h1 : F.obj.hom.app b (F.obj.left.map α (fwd F a (s, x))) = X.map α x := by
                  have hn := congrArg (fun k => k (fwd F a (s, x))) (F.obj.hom.naturality α)
                  change F.obj.hom.app b (F.obj.left.map α (fwd F a (s, x))) =
                    X.map α (F.obj.hom.app a (fwd F a (s, x))) at hn
                  rw [hn, (hfwd_spec F a (s, x)).1]
                have h2 : F.obj.left.map (ι b) (F.obj.left.map α (fwd F a (s, x))) = s := by
                  have hc : F.obj.left.map (ι b) (F.obj.left.map α (fwd F a (s, x))) =
                      F.obj.left.map (α ≫ ι b) (fwd F a (s, x)) := by
                    rw [F.obj.left.map_comp]; rfl
                  rw [hc, oneEdge_const_map hX' (fwd F a (s, x)) (α ≫ ι b) (ι a),
                    (hfwd_spec F a (s, x)).2]
                exact ((huniq F b (X.map α x) s).choose_spec.2 _ ⟨h1, h2⟩).symm }
            (by
              ext a ⟨s, x⟩
              exact (hfwd_spec F a (s, x)).1)
          inv := InducedCategory.homMk <| Over.homMk
            { app := fun a => ↾fun z => (F.obj.left.map (ι a) z, F.obj.hom.app a z)
              naturality := fun a b α => by
                ext z
                refine Prod.ext ?_ ?_
                · have hc : F.obj.left.map (ι b) (F.obj.left.map α z) =
                      F.obj.left.map (α ≫ ι b) z := by rw [F.obj.left.map_comp]; rfl
                  change F.obj.left.map (ι b) (F.obj.left.map α z) = F.obj.left.map (ι a) z
                  rw [hc]
                  exact oneEdge_const_map hX' z (α ≫ ι b) (ι a)
                · exact congrArg (fun k => k z) (F.obj.hom.naturality α) }
            (by ext a z; rfl)
          hom_inv_id := by
            apply InducedCategory.hom_ext
            apply Over.OverMorphism.ext
            ext a ⟨s, x⟩
            exact Prod.ext (hfwd_spec F a (s, x)).2 (hfwd_spec F a (s, x)).1
          inv_hom_id := by
            apply InducedCategory.hom_ext
            apply Over.OverMorphism.ext
            ext a z
            exact hfwd_eq F a z })
      (fun {F G} f => by
        apply InducedCategory.hom_ext
        apply Over.OverMorphism.ext
        ext a ⟨s, x⟩
        change fwd G a (f.hom.left.app (op ⦋0⦌) s, x) = f.hom.left.app a (fwd F a (s, x))
        have h1 : G.obj.hom.app a (f.hom.left.app a (fwd F a (s, x))) = x := by
          have hw := congrArg (fun k => k (fwd F a (s, x))) (congrArg (fun η => η.app a) f.hom.w)
          change G.obj.hom.app a (f.hom.left.app a (fwd F a (s, x))) = F.obj.hom.app a (fwd F a (s, x)) at hw
          rw [hw, (hfwd_spec F a (s, x)).1]
        have h2 : G.obj.left.map (ι a) (f.hom.left.app a (fwd F a (s, x))) =
            f.hom.left.app (op ⦋0⦌) s := by
          have hn := congrArg (fun k => k (fwd F a (s, x))) (f.hom.left.naturality (ι a))
          change f.hom.left.app (op ⦋0⦌) (F.obj.left.map (ι a) (fwd F a (s, x))) =
            G.obj.left.map (ι a) (f.hom.left.app a (fwd F a (s, x))) at hn
          rw [← hn, (hfwd_spec F a (s, x)).2]
        exact ((huniq G a x (f.hom.left.app (op ⦋0⦌) s)).choose_spec.2 _ ⟨h1, h2⟩).symm)
  let eqv : Type ≌ Sh X :=
    { functor := constSheaf X
      inverse := eval0
      unitIso := unitIso
      counitIso := counitIso
      functor_unitIso_comp := fun S => by
        apply InducedCategory.hom_ext
        apply Over.OverMorphism.ext
        ext a ⟨s, x⟩
        change fwd ((constSheaf X).obj S) a ((s, v), x) = (s, x)
        exact ((huniq ((constSheaf X).obj S) a x (s, v)).choose_spec.2 (s, x)
          ⟨rfl, Prod.ext rfl (hv (X.map (ι a) x))⟩).symm }
  exact eqv.isEquivalence_functor

private def sgn3 (i j k : ℕ) : ℤ :=
  if i = j ∨ j = k ∨ i = k then 0
  else if (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j) then 1
  else -1

private lemma sgn3_zero (i j k : ℕ) (h : i = j ∨ j = k ∨ i = k) : sgn3 i j k = 0 := by
  simp [sgn3, h]

private lemma sgn3_swap12 (i j k : ℕ) : sgn3 j i k = -sgn3 i j k := by
  unfold sgn3; split_ifs <;> omega

private lemma sgn3_swap23 (i j k : ℕ) : sgn3 i k j = -sgn3 i j k := by
  unfold sgn3; split_ifs <;> omega

private lemma sgn3_cocycle (i j k l : Fin 3) :
    sgn3 j k l - sgn3 i k l + sgn3 i j l - sgn3 i j k = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide

private def Alt2 (n : ℕ) : Type :=
  { f : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℤ //
    (∀ i j k, (i = j ∨ j = k ∨ i = k) → f i j k = 0) ∧
    (∀ i j k, f j i k = -f i j k) ∧
    (∀ i j k, f i k j = -f i j k) ∧
    (∀ i j k l, f j k l - f i k l + f i j l - f i j k = 0) }

private def K2 : SSet.{0} where
  obj n := Alt2 n.unop.len
  map α := ↾fun f => ⟨fun i j k => f.1 (α.unop.toOrderHom i) (α.unop.toOrderHom j) (α.unop.toOrderHom k),
    ⟨fun i j k h => f.2.1 _ _ _ (by rcases h with rfl | rfl | rfl <;> simp),
     fun i j k => f.2.2.1 _ _ _,
     fun i j k => f.2.2.2.1 _ _ _,
     fun i j k l => f.2.2.2.2 _ _ _ _⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem OMA.solution : type_of% @OMA.S_mo_458622.main := by
  refine ⟨constSheaf_isEquivalence, ?_, ?_⟩
  · intro X hX c _hc
    obtain ⟨s, hs⟩ := hX (op ⦋2⦌)
    refine ⟨fun _ => c s, fun t => ?_⟩
    rw [hs t]
    ring
  · have hK0 : ∀ w : K2 _⦋0⦌, w = ⟨fun _ _ _ => 0,
        ⟨fun _ _ _ _ => rfl, fun _ _ _ => by simp, fun _ _ _ => by simp, fun _ _ _ _ => by simp⟩⟩ := by
      intro w; apply Subtype.ext; funext i j k
      exact w.2.1 i j k (Or.inl (by fin_cases i; fin_cases j; rfl))
    let e0 : K2 _⦋1⦌ := ⟨fun _ _ _ => 0,
      ⟨fun _ _ _ _ => rfl, fun _ _ _ => by simp, fun _ _ _ => by simp, fun _ _ _ _ => by simp⟩⟩
    have hK1 : ∀ w : K2 _⦋1⦌, w = e0 := by
      intro w; apply Subtype.ext; funext i j k
      apply w.2.1 i j k
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
    refine ⟨K2, ⟨⟨_, hK0⟩, ⟨e0, hK1⟩⟩, fun t => t.1 0 1 2, ?_, ?_⟩
    · intro t
      change t.1 1 2 3 - t.1 0 2 3 + t.1 0 1 3 - t.1 0 1 2 = 0
      exact t.2.2.2.2 0 1 2 3
    · rintro ⟨b, hb⟩
      let d : ℤ := b e0 + 1
      let td : K2 _⦋2⦌ := ⟨fun i j k => d * sgn3 i.1 j.1 k.1,
        ⟨fun i j k h => by
          dsimp only
          rw [sgn3_zero i.1 j.1 k.1 (by rcases h with rfl | rfl | rfl <;> simp), mul_zero],
         fun i j k => by dsimp only; rw [sgn3_swap12]; ring,
         fun i j k => by dsimp only; rw [sgn3_swap23]; ring,
         fun i j k l => by
          have := sgn3_cocycle i j k l
          linear_combination d * this⟩⟩
      have h := hb td
      rw [hK1 (K2.δ 0 td), hK1 (K2.δ 1 td), hK1 (K2.δ 2 td)] at h
      have hval : td.1 0 1 2 = d := by
        change d * sgn3 0 1 2 = d
        simp [sgn3]
      change td.1 0 1 2 = b e0 - b e0 + b e0 at h
      omega

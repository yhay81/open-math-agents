import OMAStatements.S_mo_127862

open OMA.S_mo_127862

private def counitHom (G : Type*) [Group G] : Fr G {1} →* G :=
  QuotientGroup.lift _ (FreeGroup.lift id) (Subgroup.normalClosure_le_normal (by
    rintro _ ⟨g, hg, rfl⟩
    simpa [MonoidHom.mem_ker, Set.mem_singleton_iff] using hg))

private lemma counitHom_gen (G : Type*) [Group G] (g : G) :
    counitHom G (gen {1} g) = g := by
  simp [counitHom, gen]

private lemma gen_one_eq_one (G : Type*) [Group G] : gen ({1} : Set G) (1 : G) = 1 := by
  rw [gen, QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure ⟨1, rfl, rfl⟩

private lemma gen_wedge_left_one (G : Type*) [Group G] (h : G) :
    gen (wedge G) (1, h) = 1 := by
  rw [gen, QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure ⟨(1, h), Or.inl rfl, rfl⟩

private lemma gen_wedge_right_one (G : Type*) [Group G] (g : G) :
    gen (wedge G) (g, 1) = 1 := by
  rw [gen, QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure ⟨(g, 1), Or.inr rfl, rfl⟩

private lemma fr_hom_ext {G H : Type*} [Group G] [Group H]
    {f₁ f₂ : Fr G {1} →* H}
    (h : ∀ g : G, f₁ (gen {1} g) = f₂ (gen {1} g)) : f₁ = f₂ := by
  apply MonoidHom.ext; intro x
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
  have : f₁.comp (QuotientGroup.mk' _) = f₂.comp (QuotientGroup.mk' _) := by
    apply FreeGroup.ext_hom; intro g; exact h g
  exact DFunLike.congr_fun this w

private lemma fr_wedge_hom_ext {G H : Type*} [Group G] [Group H]
    {f₁ f₂ : Fr (G × G) (wedge G) →* H}
    (h : ∀ a b : G, f₁ (gen (wedge G) (a, b)) = f₂ (gen (wedge G) (a, b))) : f₁ = f₂ := by
  apply MonoidHom.ext; intro x
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
  have : f₁.comp (QuotientGroup.mk' _) = f₂.comp (QuotientGroup.mk' _) := by
    apply FreeGroup.ext_hom; rintro ⟨a, b⟩; exact h a b
  exact DFunLike.congr_fun this w

private def phiHom (G : Type*) [Group G] : Fr (G × G) (wedge G) →* Fr G {1} :=
  QuotientGroup.lift _ (FreeGroup.lift fun p : G × G =>
    gen {1} p.1 * gen {1} p.2 * (gen {1} (p.1 * p.2))⁻¹) (Subgroup.normalClosure_le_normal (by
    rintro _ ⟨⟨g, h⟩, hg | hh, rfl⟩
    · dsimp only at hg; subst hg
      change gen {1} (1 : G) * gen {1} h * (gen {1} (1 * h))⁻¹ = 1
      simp [gen_one_eq_one]
    · dsimp only at hh; subst hh
      change gen {1} g * gen {1} (1 : G) * (gen {1} (g * 1))⁻¹ = 1
      simp [gen_one_eq_one]))

private lemma phiHom_gen (G : Type*) [Group G] (g h : G) :
    phiHom G (gen (wedge G) (g, h)) = gen {1} g * gen {1} h * (gen {1} (g * h))⁻¹ := by
  simp [phiHom, gen]

private def actHom (G : Type*) [Group G] (g : G) :
    Fr (G × G) (wedge G) →* Fr (G × G) (wedge G) :=
  QuotientGroup.lift _ (FreeGroup.lift fun p : G × G =>
    gen (wedge G) (g, p.1) * gen (wedge G) (g * p.1, p.2) * (gen (wedge G) (g, p.1 * p.2))⁻¹) (Subgroup.normalClosure_le_normal (by
    rintro _ ⟨⟨a, b⟩, ha | hb, rfl⟩
    · dsimp only at ha; subst ha
      change gen (wedge G) (g, 1) * gen (wedge G) (g * 1, b) * (gen (wedge G) (g, 1 * b))⁻¹ = 1
      simp [gen_wedge_right_one]
    · dsimp only at hb; subst hb
      change gen (wedge G) (g, a) * gen (wedge G) (g * a, 1) * (gen (wedge G) (g, a * 1))⁻¹ = 1
      simp [gen_wedge_right_one]))

private lemma actHom_gen (G : Type*) [Group G] (g a b : G) :
    actHom G g (gen (wedge G) (a, b)) =
      gen (wedge G) (g, a) * gen (wedge G) (g * a, b) * (gen (wedge G) (g, a * b))⁻¹ := by
  simp [actHom, gen]

private lemma actHom_one (G : Type*) [Group G] (k : Fr (G × G) (wedge G)) :
    actHom G 1 k = k := by
  have heq : actHom G 1 = MonoidHom.id _ := by
    apply fr_wedge_hom_ext; intro a b
    simp [actHom_gen, gen_wedge_left_one]
  exact DFunLike.congr_fun heq k

private lemma actHom_mul_cocycle (G : Type*) [Group G] (g₁ g₂ : G) (k : Fr (G × G) (wedge G)) :
    actHom G g₁ (actHom G g₂ k) =
      gen (wedge G) (g₁, g₂) * actHom G (g₁ * g₂) k * (gen (wedge G) (g₁, g₂))⁻¹ := by
  have heq : (actHom G g₁).comp (actHom G g₂) =
      (MulAut.conj (gen (wedge G) (g₁, g₂))).toMonoidHom.comp (actHom G (g₁ * g₂)) := by
    apply fr_wedge_hom_ext; intro a b
    simp only [MonoidHom.comp_apply, actHom_gen, map_mul, map_inv,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_assoc]
    group
  exact DFunLike.congr_fun heq k

private lemma phiHom_actHom (G : Type*) [Group G] (g : G) (k : Fr (G × G) (wedge G)) :
    phiHom G (actHom G g k) = gen {1} g * phiHom G k * (gen {1} g)⁻¹ := by
  have heq : (phiHom G).comp (actHom G g) =
      (MulAut.conj (gen {1} g)).toMonoidHom.comp (phiHom G) := by
    apply fr_wedge_hom_ext; intro a b
    simp only [MonoidHom.comp_apply, actHom_gen, map_mul, map_inv, phiHom_gen,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group
  exact DFunLike.congr_fun heq k

/-- The crossed extension `F[G ∧ G] ×_c G` with 2-cocycle `c(g₁, g₂) = [g₁ ∧ g₂]`. -/
private structure ExtGrp (G : Type*) [Group G] where
  fst : Fr (G × G) (wedge G)
  snd : G

private lemma ExtGrp.ext' {G : Type*} [Group G] {x y : ExtGrp G}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; congr

private instance (G : Type*) [Group G] : One (ExtGrp G) := ⟨⟨1, 1⟩⟩
private instance (G : Type*) [Group G] : Mul (ExtGrp G) :=
  ⟨fun x y => ⟨x.fst * actHom G x.snd y.fst * gen (wedge G) (x.snd, y.snd), x.snd * y.snd⟩⟩
private instance (G : Type*) [Group G] : Inv (ExtGrp G) :=
  ⟨fun x => ⟨(gen (wedge G) (x.snd⁻¹, x.snd))⁻¹ * actHom G x.snd⁻¹ x.fst⁻¹, x.snd⁻¹⟩⟩

private instance (G : Type*) [Group G] : Group (ExtGrp G) where
  mul_assoc x y z := by
    apply ExtGrp.ext'
    · change (x.fst * actHom G x.snd y.fst * gen (wedge G) (x.snd, y.snd)) *
        actHom G (x.snd * y.snd) z.fst * gen (wedge G) (x.snd * y.snd, z.snd) =
        x.fst * actHom G x.snd (y.fst * actHom G y.snd z.fst * gen (wedge G) (y.snd, z.snd)) *
          gen (wedge G) (x.snd, y.snd * z.snd)
      simp only [map_mul, actHom_mul_cocycle, actHom_gen]
      group
    · exact mul_assoc x.snd y.snd z.snd
  one_mul x := by
    apply ExtGrp.ext'
    · change 1 * actHom G 1 x.fst * gen (wedge G) (1, x.snd) = x.fst
      simp [actHom_one, gen_wedge_left_one]
    · exact one_mul x.snd
  mul_one x := by
    apply ExtGrp.ext'
    · change x.fst * actHom G x.snd 1 * gen (wedge G) (x.snd, 1) = x.fst
      simp [gen_wedge_right_one]
    · exact mul_one x.snd
  inv_mul_cancel x := by
    apply ExtGrp.ext'
    · change ((gen (wedge G) (x.snd⁻¹, x.snd))⁻¹ * actHom G x.snd⁻¹ x.fst⁻¹) *
        actHom G x.snd⁻¹ x.fst * gen (wedge G) (x.snd⁻¹, x.snd) = 1
      simp only [map_inv]
      group
    · exact inv_mul_cancel x.snd

private def psiHom (G : Type*) [Group G] : Fr G {1} →* ExtGrp G :=
  QuotientGroup.lift _ (FreeGroup.lift fun g : G => (⟨1, g⟩ : ExtGrp G)) (Subgroup.normalClosure_le_normal (by
    rintro _ ⟨g, hg, rfl⟩
    rw [Set.mem_singleton_iff] at hg
    subst hg
    simp [MonoidHom.mem_ker]; rfl))

private lemma psiHom_gen (G : Type*) [Group G] (g : G) :
    psiHom G (gen {1} g) = ⟨1, g⟩ := by
  simp [psiHom, gen]

private def thetaHom (G : Type*) [Group G] : ExtGrp G →* Fr G {1} where
  toFun x := phiHom G x.fst * gen {1} x.snd
  map_one' := by simp [show (1 : ExtGrp G) = ⟨1, 1⟩ from rfl, gen_one_eq_one]
  map_mul' x y := by
    change phiHom G (x.fst * actHom G x.snd y.fst * gen (wedge G) (x.snd, y.snd)) *
      gen {1} (x.snd * y.snd) = (phiHom G x.fst * gen {1} x.snd) * (phiHom G y.fst * gen {1} y.snd)
    simp only [map_mul, phiHom_actHom, phiHom_gen]
    group

private lemma psiHom_phiHom (G : Type*) [Group G] (k : Fr (G × G) (wedge G)) :
    psiHom G (phiHom G k) = ⟨k, 1⟩ := by
  let incl : Fr (G × G) (wedge G) →* ExtGrp G :=
    { toFun := fun k => ⟨k, 1⟩
      map_one' := rfl
      map_mul' := fun k₁ k₂ => by
        apply ExtGrp.ext'
        · change k₁ * k₂ = k₁ * actHom G 1 k₂ * gen (wedge G) (1, 1)
          simp [actHom_one, gen_wedge_left_one]
        · exact (mul_one 1).symm }
  have heq : (psiHom G).comp (phiHom G) = incl := by
    apply fr_wedge_hom_ext; intro g h
    simp only [MonoidHom.comp_apply, phiHom_gen, map_mul, map_inv, psiHom_gen]
    apply ExtGrp.ext'
    · change ((1 * actHom G g 1 * gen (wedge G) (g, h)) *
        actHom G (g * h) ((gen (wedge G) ((g * h)⁻¹, g * h))⁻¹ * actHom G (g * h)⁻¹ 1⁻¹) *
        gen (wedge G) (g * h, (g * h)⁻¹)) = gen (wedge G) (g, h)
      simp only [map_one, map_inv, inv_one, one_mul, mul_one, actHom_gen,
        mul_inv_cancel, gen_wedge_left_one]
      rw [inv_mul_cancel, gen_wedge_right_one]
      group
    · change (g * h) * (g * h)⁻¹ = 1
      exact mul_inv_cancel (g * h)
  exact DFunLike.congr_fun heq k

private lemma psiHom_thetaHom (G : Type*) [Group G] (x : ExtGrp G) :
    psiHom G (thetaHom G x) = x := by
  dsimp only [thetaHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [map_mul, psiHom_phiHom, psiHom_gen]
  apply ExtGrp.ext'
  · change x.fst * actHom G 1 1 * gen (wedge G) (1, x.snd) = x.fst
    simp [gen_wedge_left_one]
  · exact one_mul x.snd

private lemma thetaHom_psiHom (G : Type*) [Group G] (w : Fr G {1}) :
    thetaHom G (psiHom G w) = w := by
  have heq : (thetaHom G).comp (psiHom G) = MonoidHom.id _ := by
    apply fr_hom_ext; intro g
    simp [thetaHom, psiHom_gen]
  exact DFunLike.congr_fun heq w

private lemma counitHom_thetaHom (G : Type*) [Group G] (x : ExtGrp G) :
    counitHom G (thetaHom G x) = x.snd := by
  have hker : ∀ k : Fr (G × G) (wedge G), counitHom G (phiHom G k) = 1 := by
    have heq : (counitHom G).comp (phiHom G) = 1 := by
      apply fr_wedge_hom_ext; intro a b
      simp [phiHom_gen, counitHom_gen]
    exact fun k => DFunLike.congr_fun heq k
  dsimp only [thetaHom, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [map_mul, hker, one_mul, counitHom_gen]

private def mapFr {X Y : Type*} (A : Set X) (B : Set Y) (f : X → Y) (hf : ∀ x ∈ A, f x ∈ B) :
    Fr X A →* Fr Y B :=
  QuotientGroup.lift _ (FreeGroup.lift (fun x => gen B (f x))) (Subgroup.normalClosure_le_normal (by
    rintro _ ⟨x, hx, rfl⟩
    change gen B (f x) = 1
    rw [gen, QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure ⟨f x, hf x hx, rfl⟩))

private lemma mapFr_gen {X Y : Type*} (A : Set X) (B : Set Y) (f : X → Y) (hf : ∀ x ∈ A, f x ∈ B) (x : X) :
    mapFr A B f hf (gen A x) = gen B (f x) := by
  simp [mapFr, gen]

theorem OMA.solution : type_of% @OMA.S_mo_127862.main := by
  refine ⟨fun G _ => counitHom G, fun G _ => phiHom G, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _ g; exact counitHom_gen G g
  · intro G _ g h; exact phiHom_gen G g h
  · intro G _
    constructor
    · intro k₁ k₂ h
      have := congrArg (psiHom G) h
      rw [psiHom_phiHom, psiHom_phiHom] at this
      exact congrArg ExtGrp.fst this
    · ext w; constructor
      · rintro ⟨k, rfl⟩
        change counitHom G (phiHom G k) = 1
        have := counitHom_thetaHom G ⟨k, 1⟩
        simpa [thetaHom, gen_one_eq_one] using this
      · intro hw
        change counitHom G w = 1 at hw
        have hsnd : (psiHom G w).snd = 1 := by
          have := counitHom_thetaHom G (psiHom G w)
          rw [thetaHom_psiHom, hw] at this
          exact this.symm
        refine ⟨(psiHom G w).fst, ?_⟩
        have h := thetaHom_psiHom G w
        dsimp only [thetaHom, MonoidHom.coe_mk, OneHom.coe_mk] at h
        rw [hsnd, gen_one_eq_one, mul_one] at h
        exact h
  · intro G _
    let e : G × Fr (G × G) (wedge G) ≃ Fr G {1} :=
      { toFun := fun p => phiHom G p.2 * gen {1} p.1
        invFun := fun w => ((psiHom G w).snd, (psiHom G w).fst)
        left_inv := fun ⟨g, k⟩ => by
          have h := psiHom_thetaHom G ⟨k, g⟩
          dsimp only [thetaHom, MonoidHom.coe_mk, OneHom.coe_mk] at h
          dsimp only; rw [h]
        right_inv := fun w => thetaHom_psiHom G w }
    exact e.bijective
  · intro G H _ _ f
    let F₁ : Fr G {1} →* Fr H {1} := mapFr {1} {1} f (fun x hx => by
      rw [Set.mem_singleton_iff] at hx; subst hx; simp)
    let F₂ : Fr (G × G) (wedge G) →* Fr (H × H) (wedge H) :=
      mapFr (wedge G) (wedge H) (fun p => (f p.1, f p.2)) (by
        rintro ⟨a, b⟩ (ha | hb)
        · left; dsimp only at ha ⊢; rw [ha, map_one]
        · right; dsimp only at hb ⊢; rw [hb, map_one])
    refine ⟨F₁, F₂, ?_, ?_, ?_, ?_⟩
    · intro g; exact mapFr_gen _ _ _ _ g
    · intro g h; exact mapFr_gen _ _ _ _ (g, h)
    · intro w
      have heq : f.comp (counitHom G) = (counitHom H).comp F₁ := by
        apply fr_hom_ext; intro g
        simp [F₁, mapFr_gen, counitHom_gen]
      exact DFunLike.congr_fun heq w
    · intro k
      have heq : F₁.comp (phiHom G) = (phiHom H).comp F₂ := by
        apply fr_wedge_hom_ext; intro a b
        simp [F₁, F₂, mapFr_gen, phiHom_gen, map_mul]
      exact DFunLike.congr_fun heq k

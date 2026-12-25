import Mathlib

/-!
# Algebraic Crossed Product of a Discrete Groupoid by an Inverse Semigroup of Bisections

Source: https://mathoverflow.net/q/476305 (question body and comments by Diego Martinez
and the asker regarding the algebraic crossed product isomorphism, the associated Fell
bundle multiplication, the failure of naive untwisted A-bimodularity, and the conditional
expectation onto the unit space).

For a discrete groupoid `dg : DGroupoid G U` with unit space `U`, we formalize:
1. Bisections (`InjOn dg.r` and `InjOn dg.d`) form an inverse semigroup under composition
   `bmul` and inversion `binv`, with `bmul (bmul s (binv s)) s = s` and commuting idempotents
   (subsets of the unit space).
2. The partial action `betaMap` on `A = U →₀ ℂ` supported on `dg.r '' s` yields the
   Fell bundle multiplication `mu s t a b = betaMap s (ptMul (betaMap (binv s) a) b)`,
   which is left `A`-linear, middle `A`-balanced, and right `A`-linear with respect to the
   twisted right action `twistRight s a c = betaMap s (ptMul (betaMap (binv s) a) c)`.
3. On the pair groupoid `Fin 2 × Fin 2`, the naive untwisted multiplication bimodule
   structure fails middle `A`-bilinearity for `mu` (matching the remark in the comments).
4. The bisection embedding `embed dg s : (U →₀ ℂ) → (G →₀ ℂ)` intertwines `mu` with
   groupoid convolution `convMul` and intertwines `betaMap (binv s) ∘ ptStar` with the
   convolution involution `convStar`.
5. For any covering inverse subsemigroup `S` of bisections, the linear map from supported
   `S`-indexed finite sums modulo the Paterson germ submodule `germSub` onto `G →₀ ℂ` is
   a bijection (realizing the algebraic isomorphism `C_c(G^0) ⋊_alg S / ~ ≃ C_c(G)`).
6. Restriction to the unit space `condExp : (G →₀ ℂ) → (U →₀ ℂ)` is a faithful, positive,
   `A`-bimodular conditional expectation retracting `embed dg bunit`.

Not stated: topological C*-completions (max, reduced, or essential norms) for general
locally compact non-Hausdorff r-discrete groupoids.

Credit: @yhay81
-/

namespace OMA.S_mo_476305

universe u

/-- A discrete groupoid with arrow type `G` and unit space `U`. -/
structure DGroupoid (G U : Type u) where
  r : G → U
  d : G → U
  unit : U → G
  inv : G → G
  mul : G → G → G
  r_unit : ∀ x, r (unit x) = x
  d_unit : ∀ x, d (unit x) = x
  r_inv : ∀ g, r (inv g) = d g
  d_inv : ∀ g, d (inv g) = r g
  inv_inv : ∀ g, inv (inv g) = g
  r_mul : ∀ {g h}, d g = r h → r (mul g h) = r g
  d_mul : ∀ {g h}, d g = r h → d (mul g h) = d h
  mul_assoc : ∀ {g h k}, d g = r h → d h = r k → mul (mul g h) k = mul g (mul h k)
  unit_mul : ∀ g, mul (unit (r g)) g = g
  mul_unit : ∀ g, mul g (unit (d g)) = g
  inv_mul : ∀ g, mul (inv g) g = unit (d g)
  mul_inv : ∀ g, mul g (inv g) = unit (r g)
  inv_mul_eq : ∀ {g h}, d g = r h → inv (mul g h) = mul (inv h) (inv g)

/-- A bisection of a discrete groupoid is a subset on which range and source are injective. -/
structure Bisection {G U : Type u} (dg : DGroupoid G U) where
  carrier : Set G
  inj_r : Set.InjOn dg.r carrier
  inj_d : Set.InjOn dg.d carrier

/-- Product of two bisections. -/
def bmul {G U : Type u} (dg : DGroupoid G U) (s t : Bisection dg) : Bisection dg where
  carrier := { k : G | ∃ g ∈ s.carrier, ∃ h ∈ t.carrier, dg.d g = dg.r h ∧ dg.mul g h = k }
  inj_r := by
    rintro k₁ ⟨g₁, hg₁, h₁, hh₁, hd₁, rfl⟩ k₂ ⟨g₂, hg₂, h₂, hh₂, hd₂, rfl⟩ hr
    rw [dg.r_mul hd₁, dg.r_mul hd₂] at hr
    have hg : g₁ = g₂ := s.inj_r hg₁ hg₂ hr
    subst hg
    have hh : h₁ = h₂ := t.inj_r hh₁ hh₂ (hd₁.symm.trans hd₂)
    subst hh
    rfl
  inj_d := by
    rintro k₁ ⟨g₁, hg₁, h₁, hh₁, hd₁, rfl⟩ k₂ ⟨g₂, hg₂, h₂, hh₂, hd₂, rfl⟩ hd
    rw [dg.d_mul hd₁, dg.d_mul hd₂] at hd
    have hh : h₁ = h₂ := t.inj_d hh₁ hh₂ hd
    subst hh
    have hg : g₁ = g₂ := s.inj_d hg₁ hg₂ (hd₁.trans hd₂.symm)
    subst hg
    rfl

/-- Inverse of a bisection. -/
def binv {G U : Type u} (dg : DGroupoid G U) (s : Bisection dg) : Bisection dg where
  carrier := dg.inv '' s.carrier
  inj_r := by
    rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩ hr
    rw [dg.r_inv, dg.r_inv] at hr
    rw [s.inj_d hg₁ hg₂ hr]
  inj_d := by
    rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩ hd
    rw [dg.d_inv, dg.d_inv] at hd
    rw [s.inj_r hg₁ hg₂ hd]

/-- The unit bisection `G^0`. -/
def bunit {G U : Type u} (dg : DGroupoid G U) : Bisection dg where
  carrier := Set.range dg.unit
  inj_r := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hr
    rw [dg.r_unit, dg.r_unit] at hr
    rw [hr]
  inj_d := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hd
    rw [dg.d_unit, dg.d_unit] at hd
    rw [hd]

/-- Finitely supported functions supported on the range of a bisection `s`. -/
def bIdeal {G U : Type u} (dg : DGroupoid G U) (s : Bisection dg) : Set (U →₀ ℂ) :=
  { a : U →₀ ℂ | ∀ x ∈ a.support, x ∈ dg.r '' s.carrier }

/-- Pointwise multiplication on `C_c(U) = U →₀ ℂ`. -/
noncomputable def ptMul {U : Type u} (a b : U →₀ ℂ) : U →₀ ℂ :=
  a.sum (fun x c => Finsupp.single x (c * b x))

/-- Pointwise complex conjugation on `C_c(U) = U →₀ ℂ`. -/
noncomputable def ptStar {U : Type u} (a : U →₀ ℂ) : U →₀ ℂ :=
  a.mapRange star (star_zero ℂ)

/-- Partial automorphism `beta_s` transporting functions on `d(s)` to `r(s)`. -/
noncomputable def betaMap {G U : Type u} (dg : DGroupoid G U) (s : Bisection dg) (b : U →₀ ℂ) :
    U →₀ ℂ :=
  letI := Classical.dec
  b.sum (fun y c => if h : ∃ g ∈ s.carrier, dg.d g = y then Finsupp.single (dg.r h.choose) c else 0)

/-- Twisted right `C_c(U)`-action on `A_s`: `a · c = beta_s(beta_{s*}(a) * c)`. -/
noncomputable def twistRight {G U : Type u} (dg : DGroupoid G U) (s : Bisection dg)
    (a c : U →₀ ℂ) : U →₀ ℂ :=
  betaMap dg s (ptMul (betaMap dg (binv dg s) a) c)

/-- Fell bundle multiplication `mu_{s,t}(a, b) = beta_s(beta_{s*}(a) * b)`. -/
noncomputable def mu {G U : Type u} (dg : DGroupoid G U) (s t : Bisection dg)
    (a b : U →₀ ℂ) : U →₀ ℂ :=
  let _ := t
  betaMap dg s (ptMul (betaMap dg (binv dg s) a) b)

/-- Canonical linear embedding `C_c(r(s)) → C_c(G)` supported on the bisection `s`. -/
noncomputable def embed {G U : Type u} (dg : DGroupoid G U) (s : Bisection dg) (a : U →₀ ℂ) :
    G →₀ ℂ :=
  letI := Classical.dec
  a.sum (fun x c => if h : ∃ g ∈ s.carrier, dg.r g = x then Finsupp.single h.choose c else 0)

/-- Convolution product on `C_c(G) = G →₀ ℂ`. -/
noncomputable def convMul {G U : Type u} (dg : DGroupoid G U) (f₁ f₂ : G →₀ ℂ) : G →₀ ℂ :=
  letI := Classical.dec
  f₁.sum (fun g c₁ => f₂.sum (fun h c₂ =>
    if dg.d g = dg.r h then Finsupp.single (dg.mul g h) (c₁ * c₂) else 0))

/-- Convolution involution `f*(g) = star(f(g⁻¹))` on `C_c(G)`. -/
noncomputable def convStar {G U : Type u} (dg : DGroupoid G U) (f : G →₀ ℂ) : G →₀ ℂ :=
  f.sum (fun g c => Finsupp.single (dg.inv g) (star c))

/-- Conditional expectation `P : C_c(G) → C_c(U)` given by restriction to units. -/
noncomputable def condExp {G U : Type u} (dg : DGroupoid G U) (f : G →₀ ℂ) : U →₀ ℂ :=
  letI := Classical.dec
  f.sum (fun g c => if g = dg.unit (dg.r g) then Finsupp.single (dg.r g) c else 0)

/-- Covering inverse subsemigroup of bisections of `dg`. -/
structure CoveringBisections {G U : Type u} (dg : DGroupoid G U) (S : Set (Bisection dg)) : Prop where
  cover : ∀ g : G, ∃ s ∈ S, g ∈ s.carrier
  mul_mem : ∀ s ∈ S, ∀ t ∈ S, bmul dg s t ∈ S
  inv_mem : ∀ s ∈ S, binv dg s ∈ S

/-- Supported elements of the algebraic pre-crossed product `⨁_{s ∈ S} A_s`. -/
def supportedSub {G U : Type u} (dg : DGroupoid G U) (S : Set (Bisection dg)) :
    Submodule ℂ (↥S →₀ (U →₀ ℂ)) where
  carrier := { p | ∀ s ∈ p.support, p s ∈ bIdeal dg s.1 }
  zero_mem' := by intro s hs; simp at hs
  add_mem' := by
    classical
    intro p q hp hq s hs x hx
    rw [Finsupp.add_apply] at hx
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with hxp | hxq
    · exact hp s (Finsupp.mem_support_iff.mpr (fun h0 => by simp [h0] at hxp)) x hxp
    · exact hq s (Finsupp.mem_support_iff.mpr (fun h0 => by simp [h0] at hxq)) x hxq
  smul_mem' := by
    intro c p hp s hs x hx
    rw [Finsupp.smul_apply] at hx
    have hpx : x ∈ (p s).support := Finsupp.support_smul hx
    exact hp s (Finsupp.mem_support_iff.mpr (fun h0 => by simp [h0] at hpx)) x hpx

/-- The canonical evaluation map `⨁_{s ∈ S} (U →₀ ℂ) →ₗ[ℂ] (G →₀ ℂ)`. -/
noncomputable def crossEval {G U : Type u} (dg : DGroupoid G U) (S : Set (Bisection dg)) :
    (↥S →₀ (U →₀ ℂ)) →ₗ[ℂ] (G →₀ ℂ) where
  toFun p := p.sum (fun s a => embed dg s.1 a)
  map_add' p q := by
    classical
    refine Finsupp.sum_add_index' (fun s => by simp [embed]) (fun s a₁ a₂ => ?_)
    exact Finsupp.sum_add_index' (fun x => by simp) (fun x c₁ c₂ => by
      split_ifs <;> simp [Finsupp.single_add])
  map_smul' c p := by
    classical
    dsimp only [RingHom.id_apply]
    rw [Finsupp.sum_smul_index' (fun s => by simp [embed]), Finsupp.smul_sum]
    refine Finsupp.sum_congr (fun s _ => ?_)
    unfold embed
    rw [Finsupp.sum_smul_index' (fun x => by simp), Finsupp.smul_sum]
    refine Finsupp.sum_congr (fun x _ => ?_)
    split_ifs <;> simp [Finsupp.smul_single]

/-- The Paterson germ submodule generated by `δ_x δ_s - δ_x δ_t` whenever `x ∈ r(s ∩ t)`. -/
noncomputable def germSub {G U : Type u} (dg : DGroupoid G U) (S : Set (Bisection dg)) :
    Submodule ℂ (↥S →₀ (U →₀ ℂ)) :=
  Submodule.span ℂ
    { v | ∃ (s t : ↥S) (x : U), (∃ g ∈ s.1.carrier ∩ t.1.carrier, dg.r g = x) ∧
        v = Finsupp.single s (Finsupp.single x (1 : ℂ)) -
            Finsupp.single t (Finsupp.single x (1 : ℂ)) }

/-- The pair groupoid on `Fin 2`. -/
def pairGpd : DGroupoid (ULift.{u} (Fin 2 × Fin 2)) (ULift.{u} (Fin 2)) where
  r p := ULift.up p.down.1
  d p := ULift.up p.down.2
  unit x := ULift.up (x.down, x.down)
  inv p := ULift.up (p.down.2, p.down.1)
  mul p q := ULift.up (p.down.1, q.down.2)
  r_unit _ := rfl
  d_unit _ := rfl
  r_inv _ := rfl
  d_inv _ := rfl
  inv_inv _ := rfl
  r_mul _ := rfl
  d_mul _ := rfl
  mul_assoc _ _ := rfl
  unit_mul _ := rfl
  mul_unit _ := rfl
  inv_mul _ := rfl
  mul_inv _ := rfl
  inv_mul_eq _ := rfl

/-- Singleton bisection of a single arrow. -/
def singletonBis {G U : Type u} (dg : DGroupoid G U) (g : G) : Bisection dg where
  carrier := {g}
  inj_r := Set.injOn_singleton dg.r g
  inj_d := Set.injOn_singleton dg.d g

theorem main : ∀ (G U : Type u) (dg : DGroupoid G U), (∀ s : Bisection dg, (bmul dg (bmul dg s (binv dg s)) s).carrier = s.carrier ∧ (bmul dg s (binv dg s)).carrier ⊆ (bunit dg).carrier) ∧ (∀ (s t : Bisection dg) (a b c : U →₀ ℂ), a ∈ bIdeal dg s → mu dg s t (ptMul c a) b = ptMul c (mu dg s t a b) ∧ mu dg s t (twistRight dg s a c) b = mu dg s t a (ptMul c b) ∧ mu dg s t a (twistRight dg t b c) = twistRight dg (bmul dg s t) (mu dg s t a b) c) ∧ (let s01 := singletonBis (pairGpd.{u}) (ULift.up (0, 1)); let t10 := singletonBis (pairGpd.{u}) (ULift.up (1, 0)); let a0 := Finsupp.single (ULift.up (0 : Fin 2)) (1 : ℂ); let b1 := Finsupp.single (ULift.up (1 : Fin 2)) (1 : ℂ); mu pairGpd s01 t10 (ptMul a0 a0) b1 ≠ mu pairGpd s01 t10 a0 (ptMul a0 b1)) ∧ (∀ (s t : Bisection dg) (a b : U →₀ ℂ), convMul dg (embed dg s a) (embed dg t b) = embed dg (bmul dg s t) (mu dg s t a b) ∧ convStar dg (embed dg s a) = embed dg (binv dg s) (betaMap dg (binv dg s) (ptStar a))) ∧ (∀ (S : Set (Bisection dg)), CoveringBisections dg S → (∀ p ∈ germSub dg S, p ∈ supportedSub dg S ∧ crossEval dg S p = 0) ∧ (∀ p ∈ supportedSub dg S, crossEval dg S p = 0 → p ∈ germSub dg S) ∧ (∀ f : G →₀ ℂ, ∃ p ∈ supportedSub dg S, crossEval dg S p = f)) ∧ ((∀ a : U →₀ ℂ, condExp dg (embed dg (bunit dg) a) = a) ∧ (∀ (a : U →₀ ℂ) (f : G →₀ ℂ), condExp dg (convMul dg (embed dg (bunit dg) a) f) = ptMul a (condExp dg f) ∧ condExp dg (convMul dg f (embed dg (bunit dg) a)) = ptMul (condExp dg f) a) ∧ (∀ f : G →₀ ℂ, (∀ x : U, 0 ≤ (condExp dg (convMul dg (convStar dg f) f) x).re ∧ (condExp dg (convMul dg (convStar dg f) f) x).im = 0) ∧ (condExp dg (convMul dg (convStar dg f) f) = 0 → f = 0))) := by sorry

end OMA.S_mo_476305

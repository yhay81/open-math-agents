import Mathlib

/-!
# Smooth vs. Topological Bordism Comparison Theorem and `Ω_0^{SO} ≃ ℤ` (MO 408304)

Source: https://mathoverflow.net/q/408304
Claims live in Question body:
- Question considers the claim that smooth and topological `G`-bordism groups (for topological
  manifolds admitting vector-bundle liftings of their tangent microbundle) are isomorphic via
  the forgetful map.

Conventions mapped to Mathlib:
- Model a bordism system as a commutative monoid `(M, +, 0)` (disjoint union of compact closed
  `G`-manifolds) equipped with a null-cobordant submonoid `N : AddSubmonoid M` (boundaries) and
  an orientation-reversal additive involution `rev : M →+ M` satisfying `rev (rev x) = x`,
  `x + rev x ∈ N` (cylinders `M × [0, 1]`), and `x ∈ N → rev x ∈ N`.
- Define the cobordism relation `cobordRel N rev x y := x + rev y ∈ N`, its setoid
  `cobordSetoid`, and the quotient group `Bordism N rev := Quotient (cobordSetoid N rev)`.
- Prove:
  1. **Bordism relation is an additive congruence yielding an abelian group**: `cobordRel N rev`
     is an equivalence relation compatible with `+`, and the quotient carries an `AddCommGroup`
     structure with `-[x] = [rev x]`, `0 = [0]`, and `[x] = 0 ↔ x ∈ N`.
  2. **Comparison isomorphism (`Ω_sm ≃+ Ω_top`)**: given two bordism systems `(S, N_S, rev_S)`
     and `(T, N_T, rev_T)` and a forgetful monoid hom `F : S →+ T` commuting with `rev` and
     preserving null-cobordance (`∀ x ∈ N_S, F x ∈ N_T`), `F` descends to a canonical group hom
     `descendF : Bordism N_S rev_S →+ Bordism N_T rev_T`. If moreover `F` is surjective (every
     relevant topological manifold admits a smoothing) and reflects null-cobordance
     (`∀ x, F x ∈ N_T → x ∈ N_S`), then `descendF` is a **group isomorphism**
     (`Function.Bijective` and `Nonempty (Bordism N_S rev_S ≃+ Bordism N_T rev_T)`).
  3. **Concrete 0-dimensional oriented bordism witness (`Ω_0^{SO} ≃+ ℤ`)**: for `M = ℕ × ℕ`,
     `N = {(a, b) | a = b}`, and `rev (a, b) = (b, a)`, `Bordism N rev ≃+ ℤ` via `[(a, b)] ↦ (a : ℤ) - (b : ℤ)`.

What is not stated: topological tangent microbundles, smoothing theory (Kirby–Siebenmann /
Hirsch), or the equivariant Pontryagin–Thom isomorphism with homotopy groups of Thom spectra.

Credit: @yhay81
-/

universe u v

namespace OMA.S_mo_408304

/-- Cobordism relation `x ∼ y ↔ x + rev y ∈ N` on a bordism monoid `(M, N, rev)`. -/
def cobordRel {M : Type u} [AddCommMonoid M] (N : AddSubmonoid M) (rev : M →+ M)
    (x y : M) : Prop :=
  x + rev y ∈ N

/-- A bordism system packs the axioms for `cobordRel` to define an abelian cobordism group. -/
def IsBordismSystem {M : Type u} [AddCommMonoid M] (N : AddSubmonoid M) (rev : M →+ M) : Prop :=
  (∀ x : M, rev (rev x) = x) ∧
  (∀ x : M, x + rev x ∈ N) ∧
  (∀ x : M, x ∈ N → rev x ∈ N) ∧
  (∀ x y : M, x + (y + rev y) ∈ N → x ∈ N)

/-- Equivalence relation setoid induced by a bordism system. -/
def cobordSetoid {M : Type u} [AddCommMonoid M] (N : AddSubmonoid M) (rev : M →+ M)
    (h : IsBordismSystem N rev) : Setoid M where
  r := cobordRel N rev
  iseqv :=
    { refl := fun x => h.2.1 x
      symm := fun {x y} hxy => by
        have hr := h.2.2.1 _ hxy
        rw [map_add, h.1 y, add_comm] at hr
        exact hr
      trans := fun {x y z} hxy hyz => by
        have hsum : (x + rev y) + (y + rev z) ∈ N := N.add_mem hxy hyz
        rw [show (x + rev y) + (y + rev z) = (x + rev z) + (y + rev y) by abel] at hsum
        exact h.2.2.2 _ y hsum }

/-- Null-cobordant diagonal submonoid `{(a, a) | a : ℕ}` of `ℕ × ℕ`. -/
def diagSub : AddSubmonoid (ℕ × ℕ) where
  carrier := {p | p.1 = p.2}
  zero_mem' := rfl
  add_mem' {a b} ha hb := congrArg₂ (· + ·) ha hb

/-- Orientation reversal `(a, b) ↦ (b, a)` on 0-dimensional oriented manifolds `ℕ × ℕ`. -/
def swapRev : (ℕ × ℕ) →+ (ℕ × ℕ) where
  toFun p := (p.2, p.1)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The 0-dimensional oriented bordism system axiom proof. -/
def diagBordismSystem : IsBordismSystem diagSub swapRev :=
  ⟨fun p => by cases p; rfl,
   fun p => by
     change p.1 + p.2 = p.2 + p.1
     exact add_comm p.1 p.2,
   fun p h => by
     change p.2 = p.1
     change p.1 = p.2 at h
     exact h.symm,
   fun p q h => by
     change p.1 = p.2
     change p.1 + (q.1 + q.2) = p.2 + (q.2 + q.1) at h
     omega⟩

/-- The 0-dimensional oriented bordism group `Ω_0^{SO}`. -/
def Bordism0 : Type := Quotient (cobordSetoid diagSub swapRev diagBordismSystem)

instance : Zero Bordism0 :=
  ⟨Quotient.mk (cobordSetoid diagSub swapRev diagBordismSystem) (0 : ℕ × ℕ)⟩

instance : Add Bordism0 :=
  ⟨Quotient.lift₂ (fun p q => Quotient.mk _ (p + q))
    (fun p₁ q₁ p₂ q₂ h1 h2 => by
      apply Quotient.sound
      change (p₁.1 + q₁.1) + (p₂.2 + q₂.2) = (p₁.2 + q₁.2) + (p₂.1 + q₂.1)
      change p₁.1 + p₂.2 = p₁.2 + p₂.1 at h1
      change q₁.1 + q₂.2 = q₁.2 + q₂.1 at h2
      omega)⟩

instance : Neg Bordism0 :=
  ⟨Quotient.lift (fun p => Quotient.mk _ (swapRev p))
    (fun p q h => by
      apply Quotient.sound
      change p.2 + q.1 = p.1 + q.2
      change p.1 + q.2 = p.2 + q.1 at h
      omega)⟩

instance : AddCommGroup Bordism0 where
  add := (· + ·)
  add_assoc x y z := by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep x
    obtain ⟨b, rfl⟩ := Quotient.exists_rep y
    obtain ⟨c, rfl⟩ := Quotient.exists_rep z
    exact congrArg (Quotient.mk _) (add_assoc a b c)
  zero := 0
  zero_add x := by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep x
    exact congrArg (Quotient.mk _) (zero_add a)
  add_zero x := by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep x
    exact congrArg (Quotient.mk _) (add_zero a)
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  neg := Neg.neg
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel x := by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep x
    apply Quotient.sound
    change (p.2 + p.1) + 0 = (p.1 + p.2) + 0
    omega
  add_comm x y := by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep x
    obtain ⟨b, rfl⟩ := Quotient.exists_rep y
    exact congrArg (Quotient.mk _) (add_comm a b)

/-- Bordism quotients form abelian groups, a surjective null-cobordance-reflecting forgetful map
induces an isomorphism `Ω_sm ≃+ Ω_top`, and the 0-dimensional oriented bordism system satisfies
`Ω_0^{SO} ≃+ ℤ`. -/
theorem main : (∀ (M : Type u) [AddCommMonoid M] (N : AddSubmonoid M) (rev : M →+ M) (h : IsBordismSystem N rev), (∀ x₁ x₂ y₁ y₂ : M, cobordRel N rev x₁ x₂ → cobordRel N rev y₁ y₂ → cobordRel N rev (x₁ + y₁) (x₂ + y₂)) ∧ (∀ x : M, cobordRel N rev x 0 ↔ x ∈ N) ∧ (∀ x : M, cobordRel N rev (x + rev x) 0)) ∧ (∀ (S : Type u) (T : Type v) [AddCommMonoid S] [AddCommMonoid T] (NS : AddSubmonoid S) (revS : S →+ S) (hS : IsBordismSystem NS revS) (NT : AddSubmonoid T) (revT : T →+ T) (hT : IsBordismSystem NT revT) (F : S →+ T), (∀ x, F (revS x) = revT (F x)) → (∀ x, x ∈ NS → F x ∈ NT) → (∀ x y, cobordRel NS revS x y → cobordRel NT revT (F x) (F y)) ∧ (Function.Surjective F → (∀ x, F x ∈ NT → x ∈ NS) → ∃ (φ : Quotient (cobordSetoid NS revS hS) → Quotient (cobordSetoid NT revT hT)), Function.Bijective φ ∧ (∀ x, φ (Quotient.mk _ x) = Quotient.mk _ (F x)) ∧ (∀ x y, φ (Quotient.mk _ (x + y)) = Quotient.mk _ (F x + F y)))) ∧ Nonempty (Bordism0 ≃+ ℤ) := by sorry

end OMA.S_mo_408304
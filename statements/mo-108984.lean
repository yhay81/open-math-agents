import Mathlib

/-!
# Weight filtrations on Hom spaces of pure and non-pure filtered vector spaces

Source: https://mathoverflow.net/q/108984 (question body and comment [1]).

The question asks whether `Hom(rat(M), rat(N))` carries a pure Hodge structure
when `M, N` are pure mixed Hodge modules (pointwise pure). Comment [1] points
out that for pure objects of the same weight the Hom space is pure of weight 0,
whereas a non-pointwise-pure object admits a non-pure Hom to a pure skyscraper.

Conventions mapped to Mathlib:
- A weight-filtered `k`-vector space is `(V, W)` with `W : ℤ → Submodule k V`.
- `isPure w W` says `∀ m < w, W m = ⊥` and `∀ m ≥ w, W m = ⊤` (so the only
  nonzero graded piece sits in weight `w`).
- `homFil W₁ W₂ r` is the submodule of linear maps `f : V₁ →ₗ[k] V₂` satisfying
  `∀ m : ℤ, ∀ v ∈ W₁ m, f v ∈ W₂ (m + r)`.
- We prove: (1) if `W₂` is monotone then `homFil W₁ W₂` is monotone in `r`,
  (2) if `isPure w₁ W₁` and `isPure w₂ W₂`, then `isPure (w₂ - w₁) (homFil W₁ W₂)`,
  (3) if `w₁ < w₂`, every weight-0 morphism `f ∈ homFil W₁ W₂ 0` vanishes, and
  (4) for the non-pure 2-dimensional space `V₁ = k × k` with weights in `{0, 1}`
  and pure skyscraper `V₂ = k` of weight `0`, `homFil W₁ W₂` is NOT pure of
  any integer weight `w : ℤ`.

Not formalized: the derived category `D^b_m(X)` of Saito's mixed Hodge modules
or Verdier duality `Δ^!(𝔻M ⊠ N)`.

Credit: @yhay81
-/

namespace OMA.S_mo_108984

universe u v w

def isPure {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    (wt : ℤ) (W : ℤ → Submodule k V) : Prop :=
  (∀ m : ℤ, m < wt → W m = ⊥) ∧ (∀ m : ℤ, wt ≤ m → W m = ⊤)

def homFil {k : Type u} [Field k] {V₁ : Type v} {V₂ : Type w}
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    (W₁ : ℤ → Submodule k V₁) (W₂ : ℤ → Submodule k V₂) (r : ℤ) :
    Submodule k (V₁ →ₗ[k] V₂) where
  carrier := {f | ∀ m : ℤ, ∀ v ∈ W₁ m, f v ∈ W₂ (m + r)}
  add_mem' hf hg m v hv := (W₂ (m + r)).add_mem (hf m v hv) (hg m v hv)
  zero_mem' _ _ _ := (W₂ _).zero_mem
  smul_mem' c _ hf m v hv := (W₂ (m + r)).smul_mem c (hf m v hv)

def nonPureFil (k : Type u) [Field k] (m : ℤ) : Submodule k (k × k) :=
  if m < 0 then ⊥
  else if m = 0 then Submodule.span k {(1, 0)}
  else ⊤

def pureZeroFil (k : Type u) [Field k] (m : ℤ) : Submodule k k :=
  if m < 0 then ⊥ else ⊤

theorem main : ∀ {k : Type u} [Field k] {V₁ : Type v} {V₂ : Type w} [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂] (W₁ : ℤ → Submodule k V₁) (W₂ : ℤ → Submodule k V₂), (Monotone W₂ → Monotone (homFil W₁ W₂)) ∧ (∀ w₁ w₂ : ℤ, isPure w₁ W₁ → isPure w₂ W₂ → isPure (w₂ - w₁) (homFil W₁ W₂)) ∧ (∀ w₁ w₂ : ℤ, w₁ < w₂ → isPure w₁ W₁ → isPure w₂ W₂ → homFil W₁ W₂ 0 = ⊥) ∧ (∀ wt : ℤ, ¬ isPure wt (homFil (nonPureFil k) (pureZeroFil k))) := by sorry

end OMA.S_mo_108984

import Mathlib

/-!
# Coincidence of Induced Tower Filtrations Under Weak Equivalence / Descent (MO 356142)

Source: https://mathoverflow.net/q/356142
Claims live in Question body:
- Question considers a tower `⋯ → W²(X) → W¹(X) → K(X)` inducing a decreasing filtration
  `Fil₁` on homotopy groups, and its Nisnevich sheafification `⋯ → W²_{Nis}(X) → W¹_{Nis}(X) → K_{Nis}(X)`
  inducing a filtration `Fil₂`, asking when `Fil₁` and `Fil₂` coincide (noting that they coincide
  when the `W^i` already satisfy Nisnevich descent, i.e., `W^i → W^i_{Nis}` are equivalences).

Conventions mapped to Mathlib:
- Model a tower of abelian groups over `K` as `W : ℕ → Type u` (`[∀ i, AddCommGroup (W i)]`),
  `K : Type u` (`[AddCommGroup K]`), step maps `step : ∀ i, W (i + 1) →+ W i`, and augmentation
  `aug : W 0 →+ K`. Define recursively `toBase W step aug : ∀ i, W i →+ K` and the induced
  decreasing filtration `towerFil W step aug i := (toBase W step aug i).range : AddSubgroup K`.
- Given a second tower `(V, K', step', aug')` and a morphism of towers `φ : ∀ i, W i →+ V i`,
  `ψ : K →+ K'` commuting with `step` and `aug`:
  1. **Decreasing filtration & functoriality**: `towerFil W (i + 1) ≤ towerFil W i`, and `ψ` maps
     `towerFil W i` into `towerFil V i` (`(towerFil W i).map ψ ≤ towerFil V i`).
  2. **Descent / equivalence implies `Fil₁ = Fil₂`**: if every `φ i` is surjective (in particular
     if every `φ i` is bijective, i.e., `W^i → W^i_{Nis}` is an equivalence), then
     `(towerFil W i).map ψ = towerFil V i` for every `i : ℕ`, and if `ψ` is bijective then
     `Fil₁` corresponds exactly to `Fil₂` under `ψ` and induces canonical isomorphisms on all
     associated graded quotients `(towerFil W i) / (towerFil W (i + 1)) ≃+ (towerFil V i) / (towerFil V (i + 1))`.
  3. **Strict inequality without descent**: explicit counterexample with `K = K' = ℤ`, `ψ = id`,
     `W 0 = ℤ`, `W (i+1) = PUnit`, `V i = ℤ` for all `i`, where `φ i` is NOT surjective for `i ≥ 1`
     and `towerFil W 1 = ⊥ < ⊤ = towerFil V 1`.

What is not stated: the Grayson filtration of algebraic `K`-theory spectra, the Dold–Kan
correspondence, or the Nisnevich sheafification functor itself.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_356142

/-- Composite map `W i →+ K` along a tower `⋯ → W (i+1) → W i → ⋯ → W 0 → K`. -/
def toBase (W : ℕ → Type u) [∀ i, AddCommGroup (W i)] {K : Type u} [AddCommGroup K]
    (step : ∀ i, W (i + 1) →+ W i) (aug : W 0 →+ K) : ∀ i, W i →+ K
  | 0 => aug
  | i + 1 => (toBase W step aug i).comp (step i)

/-- The `i`-th filtration subgroup `im(W i → K)` of `K`. -/
def towerFil (W : ℕ → Type u) [∀ i, AddCommGroup (W i)] {K : Type u} [AddCommGroup K]
    (step : ∀ i, W (i + 1) →+ W i) (aug : W 0 →+ K) (i : ℕ) : AddSubgroup K :=
  (toBase W step aug i).range

/-- Tower filtrations are decreasing and functorial, coincide (including associated graded
quotients) whenever the comparison maps `φ i` are surjective and `ψ` is bijective, and can differ
strictly without surjectivity. -/
theorem main : (∀ (W V : ℕ → Type u) [∀ i, AddCommGroup (W i)] [∀ i, AddCommGroup (V i)] (K K' : Type u) [AddCommGroup K] [AddCommGroup K'] (stepW : ∀ i, W (i + 1) →+ W i) (augW : W 0 →+ K) (stepV : ∀ i, V (i + 1) →+ V i) (augV : V 0 →+ K') (φ : ∀ i, W i →+ V i) (ψ : K →+ K'), (∀ i, (φ i).comp (stepW i) = (stepV i).comp (φ (i + 1))) → ψ.comp augW = augV.comp (φ 0) → (∀ i, towerFil W stepW augW (i + 1) ≤ towerFil W stepW augW i) ∧ (∀ i, (towerFil W stepW augW i).map ψ ≤ towerFil V stepV augV i) ∧ ((∀ i, Function.Surjective (φ i)) → ∀ i, (towerFil W stepW augW i).map ψ = towerFil V stepV augV i) ∧ ((∀ i, Function.Surjective (φ i)) → Function.Bijective ψ → ∀ i, Nonempty (((towerFil W stepW augW i) ⧸ (towerFil W stepW augW (i + 1)).addSubgroupOf (towerFil W stepW augW i)) ≃+ ((towerFil V stepV augV i) ⧸ (towerFil V stepV augV (i + 1)).addSubgroupOf (towerFil V stepV augV i))))) ∧ ∃ (W V : ℕ → Type) (_ : ∀ i, AddCommGroup (W i)) (_ : ∀ i, AddCommGroup (V i)) (stepW : ∀ i, W (i + 1) →+ W i) (augW : W 0 →+ ℤ) (stepV : ∀ i, V (i + 1) →+ V i) (augV : V 0 →+ ℤ) (φ : ∀ i, W i →+ V i), (∀ i, (φ i).comp (stepW i) = (stepV i).comp (φ (i + 1))) ∧ (AddMonoidHom.id ℤ).comp augW = augV.comp (φ 0) ∧ towerFil W stepW augW 1 < towerFil V stepV augV 1 := by sorry

end OMA.S_mo_356142
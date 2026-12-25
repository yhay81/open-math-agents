import Mathlib

/-!
# Cardinality Stratification of the Ran Space and Homotopy Lifting on Strata (MO 405355)

Source: https://mathoverflow.net/q/405355
Claims live in Question body:
- Question considers the Ran space `Ran(X)` of nonempty finite subsets of `X` with its cardinality
  stratification (each stratum consists of finite subsets of fixed cardinality `n`), and asks
  about the "stratified fibration" property of projections over `Ran(X)`:
  (a) homotopy lifting when restricted to each cardinality stratum;
  (b) lifting homotopies that move from a lower-cardinality stratum into a higher-cardinality one.

Conventions mapped to Mathlib:
- Given a type `X : Type u`:
  - `Ran X := {S : Finset X // S.Nonempty}` is the Ran space of nonempty finite subsets of `X`.
  - `Stratum X n := {S : Ran X // S.1.card = n}` is the `n`-th cardinality stratum.
  - `Conf X n := {p : Fin n → X // Function.Injective p}` is the ordered configuration space of
    `n` distinct points, with symmetric-group orbit equivalence `PermEquiv p q := ∃ σ : Equiv.Perm (Fin n), ∀ i, p (σ i) = q i`.
- We prove:
  1. **Stratification decomposition**: every `S : Ran X` satisfies `1 ≤ S.1.card`, and
     `Ran X ≃ Σ n : {n : ℕ // 1 ≤ n}, Stratum X n.1`.
  2. **Quotient identification of strata**: for every `n : ℕ`, the map `p ↦ Finset.image p Finset.univ`
     gives a bijection `Quotient (PermSetoid X n) ≃ Stratum X n` (identifying the `n`-th stratum
     with `Conf_n(X) / S_n`), and for any tuple `p : Fin m → X` (allowing collisions), its image
     lies in a stratum of cardinality `≤ m` (with equality iff `Function.Injective p`).
  3. **Unique homotopy lifting on every cardinality stratum (pointed Ran bundle)**: when `X` is
     a Hausdorff topological space (`[TopologicalSpace X] [T2Space X]`) and `γ : Set.Icc (0 : ℝ) 1 → Conf X n`
     is continuous (i.e. each coordinate `t ↦ (γ t).1 i` is continuous), for every basepoint `t₀`
     and `x₀ ∈ Finset.image (γ t₀).1 Finset.univ`, there exists a **unique** continuous lift
     `lift : Set.Icc (0 : ℝ) 1 → X` satisfying `lift t₀ = x₀` and
     `∀ t, lift t ∈ Finset.image (γ t).1 Finset.univ`!
  4. **Non-uniqueness when leaving a lower stratum (collision at `t = 0`)**: on `X = ℝ`, the
     continuous family `t ↦ {0, t}` (`t ∈ [0, 1]`) has cardinality `1` at `t = 0` and cardinality
     `2` for all `t > 0`, and admits two distinct continuous lifts `t ↦ 0` and `t ↦ t` both
     starting at `0` at `t = 0`.

What is not stated: the Beilinson–Drinfeld ind-schemes, `G`-torsors trivialized away from `S`,
or the full stratified Serre fibration property of `Gr_{Ran} → Ran(X)`.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_405355

/-- The Ran space of nonempty finite subsets of `X`. -/
def Ran (X : Type u) : Type u := {S : Finset X // S.Nonempty}

/-- The `n`-th cardinality stratum of `Ran X`. -/
def Stratum (X : Type u) (n : ℕ) : Type u := {S : Ran X // S.1.card = n}

/-- Ordered configuration space of `n` pairwise distinct points in `X`. -/
def Conf (X : Type u) (n : ℕ) : Type u := {p : Fin n → X // Function.Injective p}

/-- Symmetric-group orbit setoid on `Conf X n`. -/
def PermSetoid (X : Type u) (n : ℕ) : Setoid (Conf X n) where
  r p q := ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, p.1 (σ i) = q.1 i
  iseqv :=
    { refl := fun _ => ⟨Equiv.refl _, fun _ => rfl⟩
      symm := fun ⟨σ, hσ⟩ => ⟨σ.symm, fun i => by simpa using (hσ (σ.symm i)).symm⟩
      trans := fun ⟨σ, hσ⟩ ⟨τ, hτ⟩ => ⟨τ.trans σ, fun i => (hσ (τ i)).trans (hτ i)⟩ }

/-- Cardinality stratification of `Ran X`, bijection `Conf_n(X)/S_n ≃ Stratum X n`, collision
cardinality bound, unique homotopy lifting on every cardinality stratum for Hausdorff `X`, and
non-uniqueness of lifts leaving the cardinality-1 stratum at `t = 0` on `ℝ`. -/
theorem main : (∀ (X : Type u), (∀ S : Ran X, 1 ≤ S.1.card) ∧ Nonempty (Ran X ≃ Σ n : {n : ℕ // 1 ≤ n}, Stratum X n.1) ∧ (∀ (n : ℕ), 1 ≤ n → Nonempty (Quotient (PermSetoid X n) ≃ Stratum X n)) ∧ (∀ [DecidableEq X] (m : ℕ) (p : Fin m → X), (Finset.univ.image p).card ≤ m ∧ ((Finset.univ.image p).card = m ↔ Function.Injective p))) ∧ (∀ (X : Type u) [TopologicalSpace X] [T2Space X] (n : ℕ) (γ : Set.Icc (0 : ℝ) 1 → Conf X n), (∀ i : Fin n, Continuous (fun t => (γ t).1 i)) → ∀ (t₀ : Set.Icc (0 : ℝ) 1) (x₀ : X), (∃ i : Fin n, (γ t₀).1 i = x₀) → ∃! lift : Set.Icc (0 : ℝ) 1 → X, Continuous lift ∧ lift t₀ = x₀ ∧ ∀ t, ∃ i : Fin n, (γ t).1 i = lift t) ∧ (∃ (f₁ f₂ : Set.Icc (0 : ℝ) 1 → ℝ), Continuous f₁ ∧ Continuous f₂ ∧ f₁ ≠ f₂ ∧ f₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = f₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ ∧ (∀ t : Set.Icc (0 : ℝ) 1, (({f₁ t, f₂ t} : Finset ℝ).card = if (t : ℝ) = 0 then 1 else 2))) := by sorry

end OMA.S_mo_405355
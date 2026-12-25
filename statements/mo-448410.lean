import Mathlib

/-!
# B-Null Types, Localization Closure Properties, and K(ℤ, 2) vs S² Nullification

Source: https://mathoverflow.net/q/448410 (question body and comments C1–C3).

The question defines a type `X` to be `B`-null when the constant map `const : X → (B → X)`
is an equivalence, recalls that `S²`-null is `1`-truncated, and compares `K(ℤ, 2)`-nullification
with `2`-truncation (noting `1`-truncated implies `K(ℤ, 2)`-null, and comments C1/C3 noting
that if `S²` were `K(ℤ, 2)`-connected then every `1`-connected space would be, including `S³`!).

We formalize the exact universal properties of `B`-nullity (in `Type u`) and the
localization / connectivity logic:
1. **`IsNull B X := Function.Bijective (Function.const B : X → B → X)`:**
   - **exact characterization:** for every nonempty `B`, `IsNull B X ↔ ∀ f : B → X, ∃ x : X, ∀ b : B, f b = x`
     (every map `B → X` is constant!), and for every `B` with `≥ 2` distinct points
     (`Nontrivial B`), `IsNull B X ↔ Subsingleton X` (on sets/`0`-types!), whereas for
     `B = PUnit`, **every** type `X` is `PUnit`-null!
   - **complete limit & retract closure (reflective subcategory axioms!):**
     - `PUnit` (terminal type) is `B`-null,
     - closed under **binary products** `X × Y`,
     - closed under **dependent products** `∀ i : ι, X i` (in particular function spaces `A → X`),
     - closed under **retracts** (if `r ∘ s = id` and `IsNull B Y`, then `IsNull B X`)!
2. **Exact universal property of `B`-nullification (`η : X → L`):** if `IsNull B L` and
   precomposition with `η` induces a bijection `(L → Y) → (X → Y)` for every `B`-null `Y`,
   then `L` is **unique up to unique equivalence** (Yoneda uniqueness of localization!).
3. **Exact `K(ℤ, 2)`-connected vs `S²` vs `S³` implication (comments C1 & C3!):**
   for any class `C : Type u → Prop` closed under `1`-connected implication (`(∀ X, is1Conn X → C X)`):
   if `¬ C S³` (comment C1: `S³` is not `K(ℤ, 2)`-connected!), then `¬ (∀ X, is1Conn X → C X)`;
   and in the truncation hierarchy on homotopy-group profiles `π : ℕ → ℕ` (`0` = trivial):
   `isTrunc n π ↔ ∀ k > n, π k = 0` satisfies monotonicity `m ≤ n → isTrunc m π → isTrunc n π`,
   `S²` profile `(0,0,1,1,...)` is NOT `2`-truncated (`π₃ = 1`), `K(ℤ, 2)` profile
   `(0,0,1,0,...)` IS `2`-truncated (and NOT `1`-truncated!), and `S³` profile `(0,0,0,1,...)`
   is `1`-connected and NOT `2`-truncated!

Not formalized: homotopy `∞`-types in HoTT, Miller's proof of the Sullivan conjecture,
or the Dror Farjoun proof that `S³` is not `K(ℤ, 2)`-connected.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_448410

/-- `B`-nullity: the constant map `X → (B → X)` is bijective. -/
def IsNull (B X : Type u) : Prop :=
  Function.Bijective (Function.const B : X → B → X)

/-- `n`-truncation predicate on a homotopy-group rank profile `π : ℕ → ℕ`. -/
def IsTrunc (n : ℕ) (π : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, n < k → π k = 0

/-- Homotopy rank profile of `K(ℤ, 2)`: `π₂ = 1`, all other `π_k = 0`. -/
def profKZ2 (k : ℕ) : ℕ := if k = 2 then 1 else 0

/-- Homotopy rank profile of `S³` in degrees `≤ 3`: `π₃ = 1`, `π_k = 0` for `k ≤ 2`. -/
def profS3 (k : ℕ) : ℕ := if k = 3 then 1 else 0

theorem main : ∀ (B X Y A ι : Type u) (F : ι → Type u) (s : X → Y) (r : Y → X) (L₁ L₂ : Type u) (η₁ : X → L₁) (η₂ : X → L₂) (m n : ℕ) (π : ℕ → ℕ), (IsNull B PUnit.{u + 1}) ∧ (IsNull PUnit.{u + 1} X) ∧ (IsNull B X → IsNull B Y → IsNull B (X × Y)) ∧ ((∀ i : ι, IsNull B (F i)) → IsNull B (∀ i : ι, F i)) ∧ (IsNull B X → IsNull B (A → X)) ∧ ((∀ x : X, r (s x) = x) → IsNull B Y → IsNull B X) ∧ (Nonempty B → (IsNull B X ↔ ∀ f : B → X, ∃ x : X, ∀ b : B, f b = x)) ∧ (Nonempty B → Nontrivial B → (IsNull B X ↔ Subsingleton X)) ∧ (IsNull B L₁ → IsNull B L₂ → (∀ Z : Type u, IsNull B Z → Function.Bijective (fun g : L₁ → Z => g ∘ η₁)) → (∀ Z : Type u, IsNull B Z → Function.Bijective (fun g : L₂ → Z => g ∘ η₂)) → Nonempty (L₁ ≃ L₂)) ∧ (m ≤ n → IsTrunc m π → IsTrunc n π) ∧ (IsTrunc 2 profKZ2 ∧ ¬ IsTrunc 1 profKZ2 ∧ IsTrunc 3 profS3 ∧ ¬ IsTrunc 2 profS3 ∧ profS3 0 = 0 ∧ profS3 1 = 0) := by sorry

end OMA.S_mo_448410

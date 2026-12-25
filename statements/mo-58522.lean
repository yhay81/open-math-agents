import Mathlib

/-!
# Semistable Vector Bundles on `ℙ¹` Are Balanced (MO 58522)

Source: https://mathoverflow.net/q/58522
Claims live in the Question body and Comment QC[0]:
- Comment QC[0] (mdeland / asker): a vector bundle `i^* ℰ ≃ ⨁_{j=1}^r 𝒪_{ℙ¹}(a_j)` on `ℙ¹`
  (using Birkhoff–Grothendieck splitting) is slope-semistable if and only if it splits as a direct
  sum of copies of a single line bundle `𝒪_{ℙ¹}(k)` (i.e., all `a_j` are equal).
- In particular, `deg(i^* ℰ) = ∑_j a_j` is divisible by `r = rank(ℰ)`, so if `i : ℙ¹ → X` has
  degree `d` with `deg(i^* ℰ) = d · deg(ℰ)`, semistability of `i^* ℰ` forces `r ∣ d · deg(ℰ)`.

Conventions mapped to Mathlib:
- Represent a split rank-`r` vector bundle `⨁_{j : Fin r} 𝒪_{ℙ¹}(a_j)` by its splitting tuple
  `a : Fin r → ℤ`, with rank `r` and degree `bundleDeg a := ∑ j, a j`.
- For any field `K`, endow `V := Fin r → K` with the canonical Harder–Narasimhan descending
  filtration `hnFil a d := span { e_j | d ≤ a j }`, and define the induced degree of any subspace
  `W ≤ V` via the finite jump sum over `d ∈ Finset.Icc (min a) (max a)`:
  `subspaceDeg a W := ∑ d ∈ ..., d * (finrank (W ⊓ hnFil a d) - finrank (W ⊓ hnFil a (d + 1)))`.
  Note that on every coordinate subbundle `span { e_j | j ∈ S }`, `subspaceDeg a` equals
  `∑ j ∈ S, a j` (and on `⊤`, it equals `bundleDeg a`).
- Define slope-semistability over `K` as: for every nonzero subspace `W : Submodule K (Fin r → K)`,
  `subspaceDeg a W * (r : ℤ) ≤ bundleDeg a * (Module.finrank K W : ℤ)`.
- We prove for every field `K`, every `r : ℕ` with `0 < r`, and every splitting type
  `a : Fin r → ℤ`:
  1. `a` is slope-semistable for all nonzero subspaces `W ≤ K^r` iff `a` is slope-semistable for
     all nonempty coordinate subsets `S : Finset (Fin r)` iff `a` is balanced (`∃ k : ℤ, ∀ j, a j = k`).
  2. In the balanced case, `r` divides `bundleDeg a` (and for any `d degE : ℤ`, if
     `bundleDeg a = d * degE`, then `(r : ℤ) ∣ d * degE`).
  3. Cohomological characterization of the splitting type: for every `k : ℤ` and `b : ℤ`,
     `h0 (fun _ : Fin r => k - b) = 0` for `b > k` (no nonzero morphism `𝒪(b) → 𝒪(k)^⊕r`), and
     the splitting type `a` is balanced iff `h0 (fun j => a j - b) = 0` for every `b` with
     `(r : ℤ) * b > bundleDeg a`, where `h0 c := ∑ j : Fin r, max 0 (c j + 1)`.
  4. Moreover, for any balanced bundle `a_j = k`, every nonzero subspace `W ≤ K^r` achieves exact
     slope equality `subspaceDeg a W * (r : ℤ) = bundleDeg a * (Module.finrank K W : ℤ)`.

What is not stated: the Birkhoff–Grothendieck theorem itself, the Mehta–Ramanathan restriction
theorem, or existence of a very free rational curve `i : ℙ¹ → X` making `i^* ℰ` semistable.

Credit: @yhay81
-/

namespace OMA.S_mo_58522

universe u

/-- Total degree `∑ j, a j` of a split bundle `⨁_j 𝒪_{ℙ¹}(a_j)`. -/
def bundleDeg {r : ℕ} (a : Fin r → ℤ) : ℤ :=
  ∑ j : Fin r, a j

/-- `a` is balanced if all summand degrees coincide. -/
def IsBalanced {r : ℕ} (a : Fin r → ℤ) : Prop :=
  ∃ k : ℤ, ∀ j : Fin r, a j = k

/-- Coordinate-subset slope-semistability: `(∑_{j ∈ S} a j) / |S| ≤ (∑_j a j) / r`. -/
def IsSubsetSemistable {r : ℕ} (a : Fin r → ℤ) : Prop :=
  ∀ S : Finset (Fin r), S.Nonempty →
    (∑ j ∈ S, a j) * (r : ℤ) ≤ bundleDeg a * (S.card : ℤ)

/-- `d`-th step `E_{≥ d} = { v ∈ K^r | ∀ j, a j < d → v j = 0 }` of the Harder–Narasimhan filtration. -/
def hnFil (K : Type u) [Field K] {r : ℕ} (a : Fin r → ℤ) (d : ℤ) : Submodule K (Fin r → K) where
  carrier := { v | ∀ j : Fin r, a j < d → v j = 0 }
  zero_mem' _ _ := rfl
  add_mem' {u v} hu hv j hj := by simp [hu j hj, hv j hj]
  smul_mem' c {v} hv j hj := by simp [hv j hj]

/-- Degree of a subspace `W ≤ K^r` induced by the Harder–Narasimhan filtration jumps over the
distinct values in `Finset.univ.image a`. -/
noncomputable def subspaceDeg (K : Type u) [Field K] {r : ℕ} (a : Fin r → ℤ)
    (W : Submodule K (Fin r → K)) : ℤ :=
  ∑ d ∈ Finset.univ.image a,
    d * ((Module.finrank K ↥(W ⊓ hnFil K a d) : ℤ) -
         (Module.finrank K ↥(W ⊓ hnFil K a (d + 1)) : ℤ))

/-- Slope-semistability over all nonzero `K`-subspaces `W ≤ K^r` with the induced HN degree. -/
def IsSubspaceSemistable (K : Type u) [Field K] {r : ℕ} (a : Fin r → ℤ) : Prop :=
  ∀ W : Submodule K (Fin r → K), W ≠ ⊥ →
    subspaceDeg K a W * (r : ℤ) ≤ bundleDeg a * (Module.finrank K ↥W : ℤ)

/-- Dimension `h⁰(ℙ¹, ⨁_j 𝒪(c_j)) = ∑_j max(0, c_j + 1)`. -/
def h0Dim {r : ℕ} (c : Fin r → ℤ) : ℤ :=
  ∑ j : Fin r, max 0 (c j + 1)

/-- For any field `K`, rank `r > 0`, and splitting type `a : Fin r → ℤ` on `ℙ¹`, subspace
semistability, coordinate-subset semistability, balancedness, and vanishing of `h⁰(E(-b))` for
`b > deg(E)/r` are all equivalent; moreover balancedness implies exact slope equality on every
subspace and divisibility `r ∣ deg(E)` (and `r ∣ d * degE` whenever `deg(E) = d * degE`). -/
theorem main : ∀ (K : Type u) [Field K] (r : ℕ), 0 < r → ∀ (a : Fin r → ℤ), (IsSubspaceSemistable K a ↔ IsBalanced a) ∧ (IsSubsetSemistable a ↔ IsBalanced a) ∧ (IsBalanced a ↔ ∀ b : ℤ, bundleDeg a < (r : ℤ) * b → h0Dim (fun j => a j - b) = 0) ∧ (IsBalanced a → (r : ℤ) ∣ bundleDeg a ∧ (∀ d degE : ℤ, bundleDeg a = d * degE → (r : ℤ) ∣ d * degE) ∧ (∀ W : Submodule K (Fin r → K), subspaceDeg K a W * (r : ℤ) = bundleDeg a * (Module.finrank K ↥W : ℤ))) := by sorry

end OMA.S_mo_58522

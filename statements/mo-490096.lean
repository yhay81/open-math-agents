import Mathlib

/-!
# Properties of the Kashiwara-Schapira conic sum A \hat{+} B and failure of the mu-condition for the cusp

Source: https://mathoverflow.net/q/490096
Location: answer (score 1) on the question.

Answer context:
Explaining why Whitney/mu-stratifications are needed for microsupport estimates,
the answer recalls the Kashiwara-Schapira conic sum on T^* M:
  A \hat{+} B = {(x, p) | exists (x_n, p_n) in A, (y_n, q_n) in B with
    x_n -> x, y_n -> x, p_n + q_n -> p, and ||x_n - y_n|| * ||p_n|| -> 0},
and the mu-stratification condition N_{S_i}^* \hat{+} N_{S_i}^* ⊆ N_{S_i}^*
for each stratum S_i (equivalently for the closure of N_{S_i}^*).

Formalization conventions:
Let E be a normed real vector space (so T^* E is identified with E × E via the
standard pairing / norm). Define:
- IsConic A : ∀ x p c, (x, p) ∈ A → 0 < c → (x, c • p) ∈ A
- hatAdd A B : the exact sequential definition above (using Filter.Tendsto to
  Filter.atTop).
- cuspConormal : the conormal bundle N_C^* ⊆ (ℝ × ℝ) × (ℝ × ℝ) of the punctured
  plane cusp C = {(t^2, t^3) | t ∈ ℝ, t ≠ 0}, whose tangent vector at t is
  (2 t, 3 t^2), so covectors (a, b) satisfy 2 t a + 3 t^2 b = 0.
- linearConormal W : the conormal bundle W × W^⊥ of a linear subspace W ⊆ ℝ × ℝ.

We prove:
1. Symmetry: for all subsets A, B of E × E, hatAdd A B = hatAdd B A.
2. Inclusion of pointwise sum: {(x, p + q) | (x, p) ∈ A ∧ (x, q) ∈ B} ⊆ hatAdd A B.
3. Conicity: if A and B are conic, then hatAdd A B is conic.
4. Closedness: for any finite-dimensional normed space E (in fact any normed
   space E, by diagonalization), hatAdd A B is a closed subset of E × E.
5. Linear strata satisfy the mu-condition: for any subspace W ⊆ ℝ × ℝ,
   hatAdd (linearConormal W) (linearConormal W) = linearConormal W.
6. The punctured cusp fails the mu-condition:
   ((0, 0), (-3, 0)) ∈ hatAdd cuspConormal cuspConormal,
   yet ((0, 0), (-3, 0)) ∉ closure cuspConormal.

Not formalized: sheaf categories Sh_Λ(M), constructible sheaves, Whitney's
conditions (a)/(b), or GPS3 Proposition 4.8.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_490096

/-- Conic subset of E × E (closed under positive scaling of the covector). -/
def IsConic {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Set (E × E)) : Prop :=
  ∀ x p : E, ∀ c : ℝ, (x, p) ∈ A → 0 < c → (x, c • p) ∈ A

/-- The Kashiwara-Schapira conic sum A \hat{+} B in T^* E = E × E. -/
def hatAdd {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : Set (E × E)) : Set (E × E) :=
  {z : E × E | ∃ (x y p q : ℕ → E),
    (∀ n, (x n, p n) ∈ A) ∧
    (∀ n, (y n, q n) ∈ B) ∧
    Filter.Tendsto x Filter.atTop (nhds z.1) ∧
    Filter.Tendsto y Filter.atTop (nhds z.1) ∧
    Filter.Tendsto (fun n => p n + q n) Filter.atTop (nhds z.2) ∧
    Filter.Tendsto (fun n => ‖x n - y n‖ * ‖p n‖) Filter.atTop (nhds 0)}

/-- Pointwise fiberwise sum of two subsets of E × E. -/
def fiberAdd {E : Type u} [Add E] (A B : Set (E × E)) : Set (E × E) :=
  {z : E × E | ∃ p q : E, (z.1, p) ∈ A ∧ (z.1, q) ∈ B ∧ p + q = z.2}

/-- Conormal bundle N_W^* = {(x, p) | x ∈ W ∧ ∀ w ∈ W, w.1*p.1 + w.2*p.2 = 0}
of a linear subspace W ⊆ ℝ × ℝ. -/
def linearConormal (W : Submodule ℝ (ℝ × ℝ)) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {z | z.1 ∈ W ∧ ∀ w ∈ W, w.1 * z.2.1 + w.2 * z.2.2 = 0}

/-- Conormal bundle N_C^* of the punctured cusp C = {(t^2, t^3) | t ≠ 0}. -/
def cuspConormal : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {z | ∃ t : ℝ, t ≠ 0 ∧ z.1 = (t ^ 2, t ^ 3) ∧ 2 * t * z.2.1 + 3 * t ^ 2 * z.2.2 = 0}

theorem main : (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (A B : Set (E × E)), hatAdd A B = hatAdd B A ∧ fiberAdd A B ⊆ hatAdd A B ∧ (IsConic A → IsConic B → IsConic (hatAdd A B)) ∧ IsClosed (hatAdd A B)) ∧ (∀ W : Submodule ℝ (ℝ × ℝ), hatAdd (linearConormal W) (linearConormal W) = linearConormal W) ∧ (((0 : ℝ), (0 : ℝ)), ((-3 : ℝ), (0 : ℝ))) ∈ hatAdd cuspConormal cuspConormal ∧ (((0 : ℝ), (0 : ℝ)), ((-3 : ℝ), (0 : ℝ))) ∉ closure cuspConormal := by sorry

end OMA.S_mo_490096

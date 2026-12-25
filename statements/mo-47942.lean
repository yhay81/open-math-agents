import Mathlib

/-!
# Deforming Nonnegative to Positive Curvature on a Compact Grassmannian

Source: https://mathoverflow.net/q/47942 (question body and score-12 answer).

The question asks about Yau's problem of deforming a compact Riemannian
manifold of nonnegative sectional curvature `K >= 0` to one of positive
sectional curvature `K > 0`. The answer quotes Berger's discussion of
considering a one-parameter family `g(t)` and checking that the first
derivative `d/dt|_{t=0} K_{g(t)}(P)` is strictly positive on the critical set
where `K_{g(0)}(P) = 0`.

We formalize the exact compactness and mean-value-theorem positivity lemma
underlying Berger's remark:
1. Uniform first-order positivity on a compact space `G`: let `K : ℝ → G → ℝ`
   and `K' : ℝ → G → ℝ` be continuous on `Set.Icc 0 δ ×ˢ Set.univ` (with
   `δ > 0`) such that for every `P : G` and `t ∈ Set.Icc 0 δ`,
   `HasDerivAt (fun s => K s P) (K' t P) t`. If `∀ P : G, 0 ≤ K 0 P` and
   `∀ P : G, K 0 P = 0 → 0 < K' 0 P`, then there exists `ε > 0` (with
   `ε ≤ δ`) such that `∀ t ∈ Set.Ioo 0 ε, ∀ P : G, 0 < K t P`.
2. Sharpness (necessity of positive derivative on the zero set): if there
   exists `P₀ : G` with `K 0 P₀ = 0` and `∀ t ∈ Set.Ioo 0 δ, K' t P₀ ≤ 0`,
   then no `t ∈ Set.Ioo 0 δ` can satisfy `0 < K t P₀`.

Not stated: Riemannian metrics `g(t)`, sectional curvature tensors on
2-plane Grassmannians, and Yau's / Hopf's conjectures on `S^2 × S^2`.

Credit: @yhay81
-/

namespace OMA.S_mo_47942

universe u

theorem main : (∀ (G : Type u) [TopologicalSpace G] [CompactSpace G] (δ : ℝ) (K K' : ℝ → G → ℝ), 0 < δ → ContinuousOn (fun p : ℝ × G => K p.1 p.2) (Set.Icc 0 δ ×ˢ Set.univ) → ContinuousOn (fun p : ℝ × G => K' p.1 p.2) (Set.Icc 0 δ ×ˢ Set.univ) → (∀ t ∈ Set.Icc 0 δ, ∀ P : G, HasDerivAt (fun s => K s P) (K' t P) t) → (∀ P : G, 0 ≤ K 0 P) → (∀ P : G, K 0 P = 0 → 0 < K' 0 P) → ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ∀ t ∈ Set.Ioo 0 ε, ∀ P : G, 0 < K t P) ∧ (∀ (G : Type u) (δ : ℝ) (K K' : ℝ → G → ℝ) (P₀ : G), 0 < δ → (∀ t ∈ Set.Icc 0 δ, HasDerivAt (fun s => K s P₀) (K' t P₀) t) → K 0 P₀ = 0 → (∀ t ∈ Set.Ioo 0 δ, K' t P₀ ≤ 0) → ∀ t ∈ Set.Ioo 0 δ, K t P₀ ≤ 0) := by sorry

end OMA.S_mo_47942

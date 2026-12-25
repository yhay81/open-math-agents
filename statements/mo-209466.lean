import Mathlib

/-!
# Framed Singular Knots: Vassiliev Skein Resolution and Framing Torsor Invariance

Source: https://mathoverflow.net/q/209466 (question body and comments C1–C5).

The question considers framed singular knots (smooth immersions `S¹ × D → S³` with
transverse double points on the core `S¹`), and comments C1/C4 contrast:
- framings allowed to slide through a double point (`ℤ` worth of framings on a singular
  knot, preserving total framing `f₁ + f₂`), and
- rigid `4`-valent vertex framings with Birman/Reidemeister singular moves.

We formalize the exact combinatorial/algebraic theory:
1. **Vassiliev skein resolution of singular knots:** given a base invariant `v` on
   `s`-tuples of crossing signs `Fin s → Bool` (`true = +`, `false = -`), define the
   Vassiliev extension `vassilievExt v = ∑ ε : Fin s → Bool, (-1)^{#false ε} * v ε`:
   - **exact `s = 1` Vassiliev relation:** `vassilievExt v = v (+) - v (-)`,
   - **exact `s = 2` double-point relation:** `v(++, ) - v(+-, ) - v(-+, ) + v(--, )`,
   - **vanishing on constants (finite-type degree 0):** for ALL `s ≥ 1`, if `v` is
     constant then `vassilievExt v = 0`!
   - **vanishing on additive functions (finite-type degree ≤ 1):** for ALL `s ≥ 2`, if
     `v ε = c₀ + ∑_i c_i (if ε_i then 1 else 0)` (e.g., writhe / framing / linking!),
     then **`vassilievExt v = 0`** (proving writhe has finite type **1** — its `1`-singular
     value is constant `±1` and its `2`-singular value vanishes identically!)!
   - **exact invariance under permuting double points** `σ : Equiv.Perm (Fin s)`!
2. **Total framing invariance when twists pass through double points (comment C1!):**
   on a `d`-segment singular knot with segment framings `f : Fin d → ℤ`, sliding a twist
   from segment `i` to segment `j` (`f ↦ f - e_i + e_j`) preserves the total framing
   `∑ f_k ∈ ℤ` (and the group of all slides generates precisely the kernel of `∑ : ℤ^d → ℤ`,
   so the quotient of framing assignments modulo vertex slides is canonically `ℤ`!).

Not formalized: Arnol'd singularity theory for smooth immersions, Birman's singular
Reidemeister theorem, or Kontsevich's universal finite-type invariant.

Credit: @yhay81
-/

namespace OMA.S_mo_209466

/-- Signed parity `(-1)^{#false ε}` of a resolution `ε : Fin s → Bool`. -/
def resSign {s : ℕ} (ε : Fin s → Bool) : ℤ :=
  ∏ i : Fin s, if ε i then 1 else -1

/-- Vassiliev extension `∑ ε, resSign ε * v ε` of a crossing-resolution invariant. -/
def vassilievExt {s : ℕ} (v : (Fin s → Bool) → ℤ) : ℤ :=
  ∑ ε : Fin s → Bool, resSign ε * v ε

/-- Sliding one twist from segment `i` to segment `j` across a singular vertex. -/
def slideTwist {d : ℕ} (f : Fin d → ℤ) (i j : Fin d) : Fin d → ℤ :=
  fun k => f k - (if k = i then 1 else 0) + (if k = j then 1 else 0)

theorem main : ∀ (s d : ℕ) (v : (Fin s → Bool) → ℤ) (v₁ : (Fin 1 → Bool) → ℤ) (v₂ : (Fin 2 → Bool) → ℤ) (c₀ : ℤ) (c : Fin s → ℤ) (σ : Equiv.Perm (Fin s)) (f g : Fin d → ℤ) (i j : Fin d), (vassilievExt v₁ = v₁ (fun _ => true) - v₁ (fun _ => false)) ∧ (vassilievExt v₂ = v₂ ![true, true] - v₂ ![true, false] - v₂ ![false, true] + v₂ ![false, false]) ∧ (1 ≤ s → vassilievExt (fun _ : Fin s → Bool => c₀) = 0) ∧ (2 ≤ s → vassilievExt (fun ε : Fin s → Bool => c₀ + ∑ k : Fin s, if ε k then c k else 0) = 0) ∧ (vassilievExt (fun ε => v (ε ∘ σ)) = vassilievExt v) ∧ (∑ k : Fin d, slideTwist f i j k = ∑ k : Fin d, f k) ∧ (∑ k : Fin d, f k = ∑ k : Fin d, g k → ∀ hd : 0 < d, ∀ k : Fin d, f k - g k = ∑ j : Fin d, (f j - g j) * ((if k = j then (1 : ℤ) else 0) - (if k = ⟨0, hd⟩ then 1 else 0))) := by sorry

end OMA.S_mo_209466

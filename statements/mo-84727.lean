import Mathlib

/-!
# Dimension arithmetic for the moduli map P_g → M_g of polarized K3 surfaces

Source: https://mathoverflow.net/q/84727 (question body).

The question considers the moduli stack `P_g` of primitively polarized K3
surfaces `(S, L)` of genus `g` with a smooth curve `C ∈ |L|`, and the forgetful
morphism `c_g : P_g → M_g`, asking about the codimension of the singular locus
of its image closure `K̄_g ⊂ M̄_g`, with particular interest in `g = 10`.

Conventions mapped to Mathlib:
- Since the moduli stack `F_g` of polarized K3 surfaces has dimension `19` and
  `dim |L| = g`, `dim P_g = 19 + g`, while `dim M_g = 3 g - 3` for `g ≥ 2`.
- We prove: (1) `dim P_g > dim M_g ↔ g ≤ 10`, `dim P_g = dim M_g ↔ g = 11`, and
  `dim P_g < dim M_g ↔ 12 ≤ g`,
  (2) at `g = 10`, `dim P_10 = 29`, `dim M_10 = 27`, and `dim P_10 - dim M_10 = 2`
  (and for any morphism `dim P_g → dim M_g`, the naive expected codimension
  `max 0 (dim M_g - dim P_g)` equals `0` for `g ≤ 11` and `2 g - 22` for `g ≥ 12`),
  (3) the fiber-dimension identity: if a generic fiber has dimension `f`, then
  `dim K_g = dim P_g - f`, and `dim K_g = 3 g - 3 - codim` implies
  `codim = f + 2 g - 22` (at `g = 10`, `codim = f - 2`, matching Mukai's
  `f = 3, codim = 1`).

Not formalized: Mukai's theorem identifying `f = 3` at `g = 10` or the
codimension of `Sing(K̄_g)` inside `K̄_g`.

Credit: @yhay81
-/

namespace OMA.S_mo_84727

def dimP (g : ℤ) : ℤ := 19 + g

def dimM (g : ℤ) : ℤ := 3 * g - 3

theorem main : (∀ g : ℤ, (dimM g < dimP g ↔ g ≤ 10) ∧ (dimP g = dimM g ↔ g = 11) ∧ (dimP g < dimM g ↔ 12 ≤ g)) ∧ (dimP 10 = 29 ∧ dimM 10 = 27 ∧ dimP 10 - dimM 10 = 2) ∧ (∀ g : ℤ, max 0 (dimM g - dimP g) = if g ≤ 11 then 0 else 2 * g - 22) ∧ (∀ g f codim : ℤ, dimP g - f = dimM g - codim → codim = f + 2 * g - 22) ∧ (∀ f codim : ℤ, dimP 10 - f = dimM 10 - codim → (codim = 1 ↔ f = 3)) := by sorry

end OMA.S_mo_84727

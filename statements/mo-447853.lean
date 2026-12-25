import Mathlib

/-!
# 1D Sperner's lemma and abstract 2D Sperner parity double-counting

Source: https://mathoverflow.net/q/447853 (comment [0]).

In discussing Maehara's elementary proof of the Jordan curve theorem via
Brouwer's fixed-point theorem, comment [0] highlights the combinatorial
Sperner's lemma as the elementary foundation behind BFPT.

Conventions mapped to Mathlib:
- (1D Sperner) For any `n : ℕ` and coloring `c : Fin (n + 2) → Bool` with
  `c 0 = false` and `c (Fin.last (n + 1)) = true`, let `bichromEdges c` be the
  finset of indices `i : Fin (n + 1)` where `c i.castSucc ≠ c i.succ`.
  We prove `Odd (bichromEdges c).card` (hence `(bichromEdges c).Nonempty`).
- (Abstract 2D Sperner double-counting) Given finite sets of triangles `T` and
  edges `E` with incidence `inc : T → E → Prop` (`[DecidableRel inc]`):
  (a) double-counting identity:
      `∑ t : T, (Finset.univ.filter (inc t)).card = ∑ e : E, (Finset.univ.filter (fun t ↦ inc t e)).card`;
  (b) if every edge is either interior (incident to `2` triangles) or boundary
      (incident to `1` triangle), and every triangle is either rainbow
      (incident to `1` marked edge) or non-rainbow (incident to `0` or `2`
      marked edges), then `Odd (bdry.card) → ∃ t : T, rainbow t`.

Not formalized: geometric triangulations of the simplex, Brouwer's fixed-point
theorem, or Maehara's proof of the Jordan curve theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_447853

def bichromEdges {n : ℕ} (c : Fin (n + 2) → Bool) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i : Fin (n + 1) ↦ c i.castSucc ≠ c i.succ)

theorem main : (∀ {n : ℕ} (c : Fin (n + 2) → Bool), c 0 = false → c (Fin.last (n + 1)) = true → Odd (bichromEdges c).card ∧ (bichromEdges c).Nonempty) ∧ (∀ {T E : Type} [Fintype T] [Fintype E] (inc : T → E → Prop) [DecidableRel inc], (∑ t : T, (Finset.univ.filter (inc t)).card) = ∑ e : E, (Finset.univ.filter (fun t ↦ inc t e)).card) ∧ (∀ {T E : Type} [Fintype T] [Fintype E] (inc : T → E → Prop) [DecidableRel inc] (marked : E → Prop) [DecidablePred marked] (rainbow : T → Prop), (∀ e : E, marked e → (Finset.univ.filter (fun t ↦ inc t e)).card = 1 ∨ (Finset.univ.filter (fun t ↦ inc t e)).card = 2) → (∀ t : T, (rainbow t → (Finset.univ.filter (fun e ↦ inc t e ∧ marked e)).card = 1) ∧ (¬ rainbow t → (Finset.univ.filter (fun e ↦ inc t e ∧ marked e)).card = 0 ∨ (Finset.univ.filter (fun e ↦ inc t e ∧ marked e)).card = 2)) → Odd (Finset.univ.filter (fun e : E ↦ marked e ∧ (Finset.univ.filter (fun t ↦ inc t e)).card = 1)).card → ∃ t : T, rainbow t) := by sorry

end OMA.S_mo_447853

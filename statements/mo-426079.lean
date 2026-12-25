import Mathlib

/-!
# Singular point has residue field of infinite Tor-dimension

Source: https://mathoverflow.net/q/426079
Location: comment by Libli (score 1) on the question.

Comment statement:
The question asks for the most general conditions on a scheme X to define
a Chern character ring map ch : K(X) -> A(X)_Q from the Grothendieck group
of coherent sheaves. A comment notes that one cannot hope for the product
property on all of K(X): if x is a singular point, then Serre's theorem
ensures that k(x) ⊗^L k(x) has infinite Tor-dimension and its Chern
character is not well defined.

Formalization conventions:
Let k be any field. Consider the reduced nodal plane curve
  NodeRing k = MvPolynomial (Fin 2) k ⧸ Ideal.span {X 0 * X 1}
and the maximal ideal nodeMaximal k = RingHom.ker (nodeEval0 k) of the
node (0, 0), where nodeEval0 k evaluates both coordinates at 0.
Let R = NodeLocal k = Localization.AtPrime (nodeMaximal k) be the local ring
of the curve at this singular point, and let K = NodeResidue k be its
residue field IsLocalRing.ResidueField R viewed as an object of ModuleCat R.
We formalize the concrete singular-point witness:
1. R is a reduced Noetherian local ring whose maximal ideal is not principal
   (witnessing that (0, 0) is a genuine singular point, not a regular DVR).
2. For every n : N, Tor_n^R(K, K) (using Mathlib's
   CategoryTheory.Tor (ModuleCat.{u} R) n) is nonzero (not IsZero).
Thus K ⊗^L_R K has infinite Tor-dimension (nonvanishing Tor in every degree).

Not formalized: the general converse of Serre's theorem (regular implies
finite global dimension) and the full question on general conditions to
define the Chern character map K(X) -> A(X)_Q.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_426079

/-- The ideal (x * y) inside k[x, y]. -/
noncomputable def nodeIdeal (k : Type u) [Field k] : Ideal (MvPolynomial (Fin 2) k) :=
  Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1}

/-- Coordinate ring k[x, y] / (x * y) of the reduced nodal plane curve. -/
abbrev NodeRing (k : Type u) [Field k] : Type u :=
  MvPolynomial (Fin 2) k ⧸ nodeIdeal k

/-- Evaluation at the node (0, 0), factored through NodeRing k. -/
noncomputable def nodeEval0 (k : Type u) [Field k] : NodeRing k →+* k :=
  Ideal.Quotient.lift (nodeIdeal k) (MvPolynomial.eval (0 : Fin 2 → k)) (fun p hp => by
    rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩
    simp)

/-- Maximal ideal (x, y) corresponding to the node (0, 0). -/
noncomputable def nodeMaximal (k : Type u) [Field k] : Ideal (NodeRing k) :=
  RingHom.ker (nodeEval0 k)

instance instNodeMaximalIsPrime (k : Type u) [Field k] : (nodeMaximal k).IsPrime :=
  RingHom.ker_isPrime (nodeEval0 k)

/-- Local ring of the nodal curve k[x, y] / (x * y) at the node (0, 0). -/
abbrev NodeLocal (k : Type u) [Field k] : Type u :=
  Localization.AtPrime (nodeMaximal k)

/-- Residue field k(x) of NodeLocal k, viewed as a module over NodeLocal k. -/
noncomputable abbrev NodeResidue (k : Type u) [Field k] : ModuleCat.{u} (NodeLocal k) :=
  letI : Module (NodeLocal k) (IsLocalRing.ResidueField (NodeLocal k)) :=
    (IsLocalRing.residue (NodeLocal k)).toModule
  ModuleCat.of (NodeLocal k) (IsLocalRing.ResidueField (NodeLocal k))

theorem main : ∀ (k : Type u) [Field k], IsReduced (NodeLocal k) ∧ IsNoetherianRing (NodeLocal k) ∧ ¬ (IsLocalRing.maximalIdeal (NodeLocal k)).IsPrincipal ∧ (letI : CommRing (NodeLocal k) := OreLocalization.instCommRing; letI : CategoryTheory.MonoidalCategory (ModuleCat.{u} (NodeLocal k)) := ModuleCat.monoidalCategory; ∀ n : ℕ, ¬ CategoryTheory.Limits.IsZero (((CategoryTheory.Tor (ModuleCat.{u} (NodeLocal k)) n).obj (NodeResidue k)).obj (NodeResidue k))) := by sorry

end OMA.S_mo_426079

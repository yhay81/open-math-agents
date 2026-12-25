/-
Degree-d isogenies between elliptic curves: multiplicative degree, p+1 cyclic subgroups, and nodal degeneration

Source: https://mathoverflow.net/questions/515210
Asking how the scheme of degree-d isogenies between elliptic curves behaves
when degenerating to pointed stable genus-1 (nodal) curves on the boundary of
the compactified moduli stack M̄_{1,1}.

We formalize the exact group-theoretic and arithmetic core underlying
degree-d isogenies and their degeneration from smooth elliptic curves
(E[d] ≃ (ℤ/d)²) to nodal multiplicative fibers (G_m[d] = μ_d ≃ ℤ/d):
1. Multiplicativity of separable isogeny degree (exact kernel sequence):
   For ANY abelian groups A, B, C and surjective group homomorphisms
   f : A →+ B, g : B →+ C with finite kernels,
   Nat.card (g.comp f).ker = Nat.card f.ker * Nat.card g.ker!
2. Dual isogeny torsion bound:
   For ANY abelian groups A, B, homs φ : A →+ B, ψ : B →+ A with
   ψ.comp φ = d • id_A, every x ∈ ker φ satisfies d • x = 0 (ker φ ⊆ A[d])!
3. Smooth vs nodal d-torsion rank jump:
   For every d ≥ 2:
   - Smooth fiber model E[d] = ZMod d × ZMod d has cardinality d² and is
     d-torsion;
   - Nodal (multiplicative) fiber model μ_d = ZMod d has cardinality d and is
     NOT isomorphic to ZMod d × ZMod d (rank 1 vs rank 2)!
4. Exact count of degree-p isogenies (cyclic subgroups of order p) from E:
   For every prime p, the projective line ℙ¹(𝔽_p) parametrizing 1-dimensional
   𝔽_p-subspaces (order-p subgroups) of (ZMod p)² has EXACT cardinality p + 1!

Not formalized: constructing the moduli stack of generalized elliptic curves
and Drinfeld/Deligne–Rapoport level structures on the boundary of M̄_{1,1}.

Conventions: Explicit universe u; abelian groups via AddCommGroup;
subspaces via Submodule (ZMod p) (ZMod p × ZMod p).
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_515210

universe u

theorem main : (∀ (A B C : Type u) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (f : A →+ B) (g : B →+ C), Function.Surjective f → Function.Surjective g → Nat.card (g.comp f).ker = Nat.card f.ker * Nat.card g.ker) ∧ (∀ (A B : Type u) [AddCommGroup A] [AddCommGroup B] (d : ℕ) (φ : A →+ B) (ψ : B →+ A), (∀ a : A, ψ (φ a) = d • a) → ∀ a ∈ φ.ker, d • a = 0) ∧ (∀ (d : ℕ), 2 ≤ d → Nat.card (ZMod d × ZMod d) = d ^ 2 ∧ Nat.card (ZMod d) = d ∧ ¬ Nonempty (ZMod d ≃+ ZMod d × ZMod d)) ∧ (∀ (p : ℕ) [Fact p.Prime], Nat.card {L : Submodule (ZMod p) (ZMod p × ZMod p) // Module.finrank (ZMod p) L = 1} = p + 1) := by sorry

end OMA.S_mo_515210

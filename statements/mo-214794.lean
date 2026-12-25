import Mathlib

/-!
# Symplectic Monodromy Group `Sp_{2g}(R)` as a Subgroup of `GL_{2g}(R)`

Source: https://mathoverflow.net/questions/214794 (question body on the
motivic fundamental group of `ℳ_g` and comparing its reductive quotient to
`Sp_{2g}`).

Let `R` be a commutative ring, `g : ℕ`, and let
`J := Matrix.fromBlocks 0 I (-I) 0 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R`
be the standard symplectic matrix.
1. `J` is skew-symmetric (`Jᵀ = -J`) and satisfies `J * J = -1`.
2. The symplectic elements `Sp := {M : GL (Fin g ⊕ Fin g) R | Mᵀ * J * M = J}`
   form a `Subgroup (GL (Fin g ⊕ Fin g) R)`.
3. Every `M ∈ Sp` preserves the standard symplectic pairing
   `(M *ᵥ u) ⬝ᵥ (J *ᵥ (M *ᵥ v)) = u ⬝ᵥ (J *ᵥ v)`.

What is not formalized: computing the Tannakian fundamental group `π₁^mot(ℳ_g)`
of relative motives over the moduli stack `ℳ_g`.

Credit: @yhay81
-/

namespace OMA.S_mo_214794

theorem main : ∀ (R : Type) [CommRing R] (g : ℕ), let I : Matrix (Fin g) (Fin g) R := 1; let Z : Matrix (Fin g) (Fin g) R := 0; let J : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R := Matrix.fromBlocks Z I (-I) Z; J.transpose = -J ∧ J * J = -1 ∧ (∃ H : Subgroup (Matrix.GeneralLinearGroup (Fin g ⊕ Fin g) R), ∀ M, M ∈ H ↔ M.val.transpose * J * M.val = J) ∧ (∀ (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) (u v : Fin g ⊕ Fin g → R), M.transpose * J * M = J → dotProduct (M.mulVec u) (J.mulVec (M.mulVec v)) = dotProduct u (J.mulVec v)) := by sorry

end OMA.S_mo_214794

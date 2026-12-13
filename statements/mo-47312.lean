import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Complex.Order

/-!
# Positive decomposition of $A \otimes 1 + 1 \otimes C$

Source: https://mathoverflow.net/questions/47312 (question body, parenthetical remark).
Credit: @yhay81

The question states as a known fact that in a tensor product $A \otimes A$ of unital
$C^*$-algebras, a positive element of the form $a \otimes 1 + 1 \otimes c$ can always be
written with $a, c \ge 0$. Here we state this for finite-dimensional matrix algebras
$M_n(\mathbb{C}) \otimes M_m(\mathbb{C})$ with $n, m \ge 1$, Hermitian matrices $A, C$,
Kronecker product `Matrix.kroneckerMap (· * ·)`, and positivity `Matrix.PosSemidef`.

Not stated here: the general $C^*$-algebra case and the $2 \times 2$ block matrix
decomposition question asked in the thread.
-/

namespace OMA.S_mo_47312

open scoped ComplexOrder

theorem main :
    ∀ {n m : ℕ} (_ : 1 ≤ n) (_ : 1 ≤ m)
      (A : Matrix (Fin n) (Fin n) ℂ) (C : Matrix (Fin m) (Fin m) ℂ),
      A.IsHermitian → C.IsHermitian →
      (Matrix.kroneckerMap (· * ·) A (1 : Matrix (Fin m) (Fin m) ℂ) +
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ) C).PosSemidef →
      ∃ (A' : Matrix (Fin n) (Fin n) ℂ) (C' : Matrix (Fin m) (Fin m) ℂ),
        A'.PosSemidef ∧ C'.PosSemidef ∧
        Matrix.kroneckerMap (· * ·) A' (1 : Matrix (Fin m) (Fin m) ℂ) +
          Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ) C' =
        Matrix.kroneckerMap (· * ·) A (1 : Matrix (Fin m) (Fin m) ℂ) +
          Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℂ) C := by
  sorry

end OMA.S_mo_47312

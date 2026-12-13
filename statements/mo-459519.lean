import Mathlib.RingTheory.Ideal.Span
import Mathlib.Order.SupIndep
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Prime.Defs

/-!
# Infinite Goldie dimension from torsion at infinitely many primes

Source: https://mathoverflow.net/questions/459519 (the last note in the question body).
Credit: @yhay81

The question asks for the Goldie (uniform) dimension of the `p`-local ring of stable stems: the
largest `n` such that there are nonzero ideals `I_1, ..., I_n` whose sum is direct. Its last note
says that without localizing the answer is `∞`, because the stable stems contain nonzero
`p`-primary torsion for every prime `p` and the `p`-primary parts of different primes form a
direct sum.

The algebraic step behind that note is stated here for any commutative ring `R`: if for
infinitely many primes `p` there is a nonzero `x ∈ R` with `p ^ k * x = 0` for some `k`, then for
every `n` there are `n` nonzero ideals of `R` whose sum is direct (`iSupIndep`: each one meets the
sum of the others only in `0`), so the Goldie dimension of `R` is infinite.

Not stated here: the stable stems themselves (that they have such torsion for every prime), and
the question's actual subject, the Goldie dimension of the `p`-local stable stems.
-/

namespace OMA.S_mo_459519

theorem main :
    ∀ (R : Type) [CommRing R],
      {p : ℕ | p.Prime ∧ ∃ x : R, x ≠ 0 ∧ ∃ k : ℕ, (p : R) ^ k * x = 0}.Infinite →
        ∀ n : ℕ, ∃ I : Fin n → Ideal R, (∀ i, I i ≠ ⊥) ∧ iSupIndep I := by
  sorry

end OMA.S_mo_459519

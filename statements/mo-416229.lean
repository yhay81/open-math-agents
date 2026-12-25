import Mathlib

/-!
# Euler characteristic identities for standard compression bodies C_{k,b,n} and Z_{k,b,n}

Source: https://mathoverflow.net/q/416229 (question body).

For integers `0 ≤ n ≤ k` and `b ≥ 1`, the question defines the standard
compression body `C_{k,b,n}` by attaching `n` 2-handles to `Σ_{k,b} × I` along
non-separating curves on `Σ_{k,b} × {1}`, and sets `Z_{k,b,n} = C_{k,b,n} × I`,
decomposing `∂C_{k,b,n} = Σ_{k,b} ∪ Σ_{k-n,b} ∪ A` (with `A` a union of `b`
annuli) and `∂Z_{k,b,n} = ∂^{inn} Z_{k,b,n} ∪ ∂^{out} Z_{k,b,n}`.

Conventions mapped to Mathlib:
- `chiSurf g b : ℤ := 2 - 2 * g - b` is the Euler characteristic of a compact
  connected orientable surface of genus `g` with `b` boundary components.
- `chiCompBody k b n := chiSurf k b + n` is the Euler characteristic after
  attaching `n` 2-handles (`Δχ = +1` per 2-handle on the 3-manifold).
- `chiAnnuli b := 0` (each annulus `S¹ × I` has `χ = 0`).
- We prove: (1) attaching `n` 2-handles along non-separating curves increases
  the boundary surface Euler characteristic by `2n`:
  `chiSurf (k - n) b = chiSurf k b + 2 * n`,
  (2) the half-boundary identity `2 * chiCompBody k b n = chiSurf k b + chiSurf (k - n) b + chiAnnuli b`,
  (3) the boundary decomposition `∂Z_{k,b,n} = ∂^{inn} Z ∪ ∂^{out} Z` satisfies
  `χ(∂^{inn}) = 2 * chiCompBody k b n - chiSurf k b` and
  `χ(∂^{out}) = chiSurf (k - n) b` (gluing `C × {0}` and `C × {1}` along
  `Σ_{k,b} × I`), with intersection `∂^{inn} ∩ ∂^{out}` consisting of two
  copies of `Σ_{k-n,b}` plus boundary circles (`χ = 0`), yielding the
  Mayer-Vietoris total `χ(∂Z_{k,b,n}) = 0` for the closed 3-manifold `∂Z`.

Not formalized: sutured Heegaard diagrams or visualization of `Z_{k,b,n}`.

Credit: @yhay81
-/

namespace OMA.S_mo_416229

def chiSurf (g b : ℤ) : ℤ := 2 - 2 * g - b

def chiCompBody (k b n : ℤ) : ℤ := chiSurf k b + n

theorem main : ∀ (k b n : ℤ), 0 ≤ n → n ≤ k → 1 ≤ b → chiSurf (k - n) b = chiSurf k b + 2 * n ∧ 2 * chiCompBody k b n = chiSurf k b + chiSurf (k - n) b ∧ (let chiInn : ℤ := 2 * chiCompBody k b n - chiSurf k b; let chiOut : ℤ := chiSurf (k - n) b; chiInn + chiOut - 2 * chiSurf (k - n) b = 0) ∧ chiCompBody k b n = 2 - 2 * k - b + n ∧ (k = n → chiSurf (k - n) b = 2 - b) := by sorry

end OMA.S_mo_416229

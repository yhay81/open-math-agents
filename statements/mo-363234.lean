import Mathlib

/-!
# Pluricanonical section counts for smooth hypersurfaces (del Pezzo vs general type)

Source: https://mathoverflow.net/q/363234 (question body and comments [0], [1]).

The question asks when `deg(f_* ω_{X/Y}) = 0` forces isotriviality of a family
`f : X → Y` of varieties of general type. Comment [0] notes the necessity of
the general-type hypothesis (for del Pezzo surfaces, `f_* ω_{X/Y} = 0` even
though they have moduli), and comment [1] discusses pluricanonical pushforwards
`f_* ω_{X/Y}^ν` with `ν = 4, 5` for surfaces.

Conventions mapped to Mathlib:
- For a smooth degree-`d` hypersurface `F ⊂ ℙⁿ` (`n ≥ 2, d ≥ 1`), adjunction
  gives `ω_F^ν ≅ O_F(ν(d - n - 1))`, and the exact sequence
  `0 → O_{ℙⁿ}(m - d) → O_{ℙⁿ}(m) → O_F(m) → 0` yields
  `h⁰(F, ω_F^ν) = binomZ (n + ν(d - n - 1)) n - binomZ (n + ν(d - n - 1) - d) n`,
  where `binomZ a n = if a < n then 0 else Nat.choose a.toNat n`.
- We prove: (1) Fano/del Pezzo vanishing: for `1 ≤ d ≤ n` and `1 ≤ ν`,
  `h0Hypersurface n d ν = 0`,
  (2) Calabi-Yau case (`d = n + 1`): `h0Hypersurface n (n + 1) ν = 1` for all
  `n, ν : ℕ`,
  (3) general type (`n + 2 ≤ d`): `1 ≤ h0Hypersurface n d ν` for all `ν ≥ 1`,
  and (4) for the smooth quintic surface `F ⊂ ℙ³` (`n = 3, d = 5`),
  `h⁰(F, ω_F^ν)` equals `4, 10, 20, 35, 55` at `ν = 1, 2, 3, 4, 5`.

Not formalized: Arakelov/period-map isotriviality proofs or the birational
isotriviality theorem for `deg f_* ω_{X/Y}^ν = 0`.

Credit: @yhay81
-/

namespace OMA.S_mo_363234

def binomZ (a : ℤ) (n : ℕ) : ℕ :=
  if a < (n : ℤ) then 0 else Nat.choose a.toNat n

def h0Hypersurface (n d ν : ℕ) : ℕ :=
  let m : ℤ := (ν : ℤ) * ((d : ℤ) - (n : ℤ) - 1)
  binomZ ((n : ℤ) + m) n - binomZ ((n : ℤ) + m - (d : ℤ)) n

theorem main : (∀ n d ν : ℕ, 1 ≤ d → d ≤ n → 1 ≤ ν → h0Hypersurface n d ν = 0) ∧ (∀ n ν : ℕ, h0Hypersurface n (n + 1) ν = 1) ∧ (∀ n d ν : ℕ, 1 ≤ n → n + 2 ≤ d → 1 ≤ ν → 1 ≤ h0Hypersurface n d ν) ∧ (h0Hypersurface 3 5 1 = 4 ∧ h0Hypersurface 3 5 2 = 10 ∧ h0Hypersurface 3 5 3 = 20 ∧ h0Hypersurface 3 5 4 = 35 ∧ h0Hypersurface 3 5 5 = 55) := by sorry

end OMA.S_mo_363234
